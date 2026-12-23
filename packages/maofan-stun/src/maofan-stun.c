/*
 * maofan-stun: Minimal static RFC 5780 STUN NAT detector for OpenWrt.
 * Zero external runtime dependencies, ~25 KB when statically linked with musl.
 *
 * Uses one UDP socket for both Mapping and Filtering tests. Filtering runs
 * first so probing OTHER-ADDRESS cannot affect the filtering classification.
 */

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <getopt.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

#define MAOFAN_STUN_VER "1.6.1"
#define STUN_MAX_REQUESTS 7
#define STUN_RM           16
#define STUN_MAGIC_COOKIE 0x2112A442u
#define STUN_BINDING_REQ  0x0001u
#define STUN_BINDING_RESP 0x0101u
#define ATTR_MAPPED_ADDR  0x0001u
#define ATTR_CHANGE_REQ   0x0003u
#define ATTR_CHANGED_ADDR 0x0005u
#define ATTR_XOR_MAPPED   0x0020u
#define ATTR_RESP_ORIGIN  0x802Bu
#define ATTR_OTHER_ADDR   0x802Cu

typedef struct {
	uint32_t ip;   /* network byte order */
	uint16_t port; /* host byte order */
	int valid;
} addr4_t;

typedef struct {
	addr4_t mapped;
	addr4_t other;
	addr4_t response_origin;
	addr4_t local; /* destination address of the received STUN response from IP_PKTINFO */
} stun_resp_t;

typedef enum {
	// The mapping behavior is unknown or has not been determined.
	MAPPING_BEHAVIOR_UNKNOWN,
	// The STUN server does not support the required features for the mapping test.
	MAPPING_BEHAVIOR_UNSUPPORTED_SERVER,
	// No NAT is present; the client has a direct public address.
	MAPPING_BEHAVIOR_DIRECT,
	// Endpoint-Independent Mapping: the NAT reuses the same mapped address for all destinations.
	MAPPING_BEHAVIOR_ENDPOINT_INDEPENDENT,
	// Address-Dependent Mapping: the NAT assigns a different mapped address for each distinct destination address.
	MAPPING_BEHAVIOR_ADDRESS_DEPENDENT,
	// Address and Port-Dependent Mapping: the NAT assigns a different mapped address for each distinct destination address and port.
	MAPPING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT,
	// The mapping behavior test failed.
	MAPPING_BEHAVIOR_FAIL
} mapping_behavior_t;

typedef enum {
	// The filtering behavior is unknown or has not been determined.
	FILTERING_BEHAVIOR_UNKNOWN,
	// The STUN server does not support the required features for the filtering test.
	FILTERING_BEHAVIOR_UNSUPPORTED_SERVER,
	// Endpoint-Independent Filtering: the NAT allows packets from any source address and port.
	FILTERING_BEHAVIOR_ENDPOINT_INDEPENDENT,
	// Address-Dependent Filtering: the NAT only allows packets from the same source address the endpoint previously sent to.
	FILTERING_BEHAVIOR_ADDRESS_DEPENDENT,
	// Address and Port-Dependent Filtering: the NAT only allows packets from the same source address and port the endpoint previously sent to.
	FILTERING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT,
	// Filtering test applies only to UDP.
	FILTERING_BEHAVIOR_NONE
} filtering_behavior_t;

typedef enum {
	STUN_REQ_OK,
	STUN_REQ_PARSE_FAILED,
	STUN_REQ_FROM_MISMATCH,
	STUN_REQ_TIMEOUT
} stun_request_status_t;

static int64_t monotonic_ms(void) {
	struct timespec ts;
	if (clock_gettime(CLOCK_MONOTONIC, &ts) < 0) return -1;
	return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static uint16_t rd16(const uint8_t *p) {
	return (uint16_t)(((uint16_t)p[0] << 8) | p[1]);
}

static uint32_t rd32(const uint8_t *p) {
	return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
	       ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static void wr16(uint8_t *p, uint16_t v) {
	p[0] = (uint8_t)((v >> 8) & 0xFF);
	p[1] = (uint8_t)(v & 0xFF);
}

static void wr32(uint8_t *p, uint32_t v) {
	p[0] = (uint8_t)((v >> 24) & 0xFF);
	p[1] = (uint8_t)((v >> 16) & 0xFF);
	p[2] = (uint8_t)((v >> 8) & 0xFF);
	p[3] = (uint8_t)(v & 0xFF);
}

static int is_public4(uint32_t ip_net) {
	uint32_t h = ntohl(ip_net);
	uint8_t o0 = (uint8_t)((h >> 24) & 0xFF);
	uint8_t o1 = (uint8_t)((h >> 16) & 0xFF);
	uint8_t o2 = (uint8_t)((h >> 8) & 0xFF);
	if (o0 == 0 || o0 == 10 || o0 == 127 || o0 >= 224) return 0;
	if (o0 == 100 && o1 >= 64 && o1 <= 127) return 0;
	if (o0 == 169 && o1 == 254) return 0;
	if (o0 == 172 && o1 >= 16 && o1 <= 31) return 0;
	if (o0 == 192 && o1 == 0 && (o2 == 0 || o2 == 2)) return 0;
	if (o0 == 192 && o1 == 88 && o2 == 99) return 0;
	if (o0 == 192 && o1 == 168) return 0;
	/* 198.18.0.0/15: benchmark / proxy Fake-IP pool */
	if (o0 == 198 && (o1 == 18 || o1 == 19)) return 0;
	if (o0 == 198 && o1 == 51 && o2 == 100) return 0;
	if (o0 == 203 && o1 == 0 && o2 == 113) return 0;
	return 1;
}

static int fill_random(uint8_t *buf, size_t n) {
	if (n == 0) return 1;
	if (!buf) return 0;

	size_t got = 0;
	while (got < n) {
		ssize_t r = getrandom(buf + got, n - got, 0);
		if (r < 0) {
			if (errno == EINTR) continue;
			if (errno == ENOSYS) break; // 老内核不支持 getrandom，走下面兜底
			return 0;
		}
		if (r == 0) return 0;
		got += (size_t)r;
	}
	if (got == n) return 1;

	int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
	if (fd < 0) return 0;
	while (got < n) {
		ssize_t r = read(fd, buf + got, n - got);
		if (r < 0 && errno == EINTR) continue;
		if (r <= 0) break;
		got += (size_t)r;
	}
	close(fd);
	return got == n;
}

static void json_escape(const char *s) {
	putchar('"');
	if (s) {
		for (; *s; s++) {
			unsigned char c = (unsigned char)*s;
			if (c == '"' || c == '\\') {
				putchar('\\');
				putchar(c);
			} else if (c >= 0x20) {
				putchar(c);
			}
		}
	}
	putchar('"');
}

static int enable_pktinfo(int fd) {
#ifdef IP_PKTINFO
	int enable = 1;
	return setsockopt(fd, IPPROTO_IP, IP_PKTINFO, &enable, sizeof(enable)) == 0;
#else
	(void)fd;
	errno = ENOTSUP;
	return 0;
#endif
}

static int create_bound_udp(const char *wan_ip, const char *wan_dev,
                            uint16_t local_port) {
	int fd = socket(AF_INET, SOCK_DGRAM, 0);
	if (fd < 0) return -1;

#ifdef SO_BINDTODEVICE
	if (wan_dev && wan_dev[0]) {
		size_t len = strlen(wan_dev);
		if (len > 32) {
			close(fd);
			return -1;
		}
		if (setsockopt(fd, SOL_SOCKET, SO_BINDTODEVICE, wan_dev, (socklen_t)(len + 1)) < 0) {
			close(fd);
			return -1;
		}
	}
#else
	(void)wan_dev;
#endif

	struct sockaddr_in local;
	memset(&local, 0, sizeof(local));
	local.sin_family = AF_INET;
	local.sin_port = htons(local_port);
	if (wan_ip && wan_ip[0]) {
		if (inet_pton(AF_INET, wan_ip, &local.sin_addr) != 1) {
			close(fd);
			return -1;
		}
	} else {
		local.sin_addr.s_addr = htonl(INADDR_ANY);
	}
	if (bind(fd, (struct sockaddr *)&local, sizeof(local)) < 0) {
		close(fd);
		return -1;
	}
	return fd;
}

static int dns_decode_name(const uint8_t *buf, size_t len, size_t off,
                           uint8_t *out, size_t *out_len) {
	size_t pos = off, end = 0, expanded = 0, hops = 0;
	int jumped = 0;

	if (!buf || !out_len || off >= len) return -1;

	for (;;) {
		if (pos >= len) return -1;
		uint8_t label = buf[pos];

		if ((label & 0xC0) == 0xC0) {
			if (pos + 1 >= len) return -1;
			size_t target = ((size_t)(label & 0x3F) << 8) | buf[pos + 1];
			if (target >= len || ++hops > len / 2 + 1) return -1;
			if (!jumped) {
				end = pos + 2;
				jumped = 1;
			}
			pos = target;
			continue;
		}
		if (label & 0xC0) return -1;

		pos++;
		if (label == 0) {
			if (expanded >= 255) return -1;
			if (out) out[expanded] = 0;
			expanded++;
			if (!jumped) end = pos;
			*out_len = expanded;
			return (int)end;
		}

		if ((size_t)label > len - pos || expanded + 1 + label > 255)
			return -1;
		if (out) {
			out[expanded] = label;
			memcpy(out + expanded + 1, buf + pos, label);
		}
		expanded += 1 + label;
		pos += label;
	}
}

static int dns_skip_name(const uint8_t *buf, size_t len, size_t off) {
	size_t name_len;
	return dns_decode_name(buf, len, off, NULL, &name_len);
}

static int dns_name_equal(const uint8_t *a, size_t a_len,
                          const uint8_t *b, size_t b_len) {
	if (!a || !b || a_len != b_len) return 0;

	for (size_t i = 0; i < a_len; i++) {
		uint8_t ac = a[i], bc = b[i];
		if (ac >= 'A' && ac <= 'Z') ac = (uint8_t)(ac + ('a' - 'A'));
		if (bc >= 'A' && bc <= 'Z') bc = (uint8_t)(bc + ('a' - 'A'));
		if (ac != bc) return 0;
	}
	return 1;
}

static int query_dns_a_direct(const char *domain, const char *dns_ip,
                              const char *wan_ip, const char *wan_dev,
                              int timeout_ms, uint32_t *out_ip) {
	struct sockaddr_in dest;
	memset(&dest, 0, sizeof(dest));
	dest.sin_family = AF_INET;
	dest.sin_port = htons(53);
	if (inet_pton(AF_INET, dns_ip, &dest.sin_addr) != 1)
		return 0;

	int fd = create_bound_udp(wan_ip, wan_dev, 0);
	if (fd < 0) return 0;

	uint8_t pkt[512];
	memset(pkt, 0, sizeof(pkt));
	if (!fill_random(pkt, 2)) {
		close(fd);
		return 0;
	}
	pkt[2] = 0x01; /* RD */
	pkt[5] = 0x01; /* QDCOUNT = 1 */

	if (!domain || !*domain) {
		close(fd);
		return 0;
	}

	size_t pos = 12;
	size_t wire_name_len = 1; /* Include the terminating root label. */
	const char *p = domain;
	while (*p) {
		const char *dot = strchr(p, '.');
		size_t llen = dot ? (size_t)(dot - p) : strlen(p);
		if (llen == 0 || llen > 63 ||
		    wire_name_len + 1 + llen > 255 ||
		    pos + 1 + llen + 1 + 4 > sizeof(pkt)) {
			close(fd);
			return 0;
		}
		pkt[pos++] = (uint8_t)llen;
		memcpy(pkt + pos, p, llen);
		pos += llen;
		wire_name_len += 1 + llen;
		if (!dot) break;
		p = dot + 1;
	}
	pkt[pos++] = 0;
	size_t qname_len = pos - 12;
	wr16(pkt + pos, 1); pos += 2; /* QTYPE A */
	wr16(pkt + pos, 1); pos += 2; /* QCLASS IN */

	uint8_t rx[1500];
	ssize_t rxlen = -1;
	for (int attempt = 0; attempt < 2; attempt++) {
		ssize_t sent;
		do {
			sent = sendto(fd, pkt, pos, 0, (struct sockaddr *)&dest, sizeof(dest));
		} while (sent < 0 && errno == EINTR);
		if (sent != (ssize_t)pos) continue;

		struct pollfd pfd = { .fd = fd, .events = POLLIN };
		int pr = poll(&pfd, 1, timeout_ms > 1200 ? 1200 : timeout_ms);
		if (pr <= 0 || !(pfd.revents & POLLIN)) continue;
		struct sockaddr_in from;
		socklen_t flen = sizeof(from);
		ssize_t n = recvfrom(fd, rx, sizeof(rx), 0, (struct sockaddr *)&from, &flen);
		if (n < 12) continue;
		if (rx[0] != pkt[0] || rx[1] != pkt[1]) continue;
		if (from.sin_addr.s_addr != dest.sin_addr.s_addr || ntohs(from.sin_port) != 53)
			continue;
		if (!(rx[2] & 0x80) || (rx[2] & 0x7A) || (rx[3] & 0x4F) ||
		    rd16(rx + 4) != 1)
			continue;
		rxlen = n;
		break;
	}
	close(fd);
	if (rxlen < 12) return 0;

	uint16_t an = rd16(rx + 6);
	uint8_t response_qname[255];
	size_t response_qname_len = 0;
	int cur = dns_decode_name(rx, (size_t)rxlen, 12,
	                          response_qname, &response_qname_len);
	if (cur < 0 ||
	    !dns_name_equal(response_qname, response_qname_len, pkt + 12, qname_len) ||
	    (size_t)cur + 4 > (size_t)rxlen ||
	    rd16(rx + cur) != 1 || rd16(rx + cur + 2) != 1)
		return 0;
	cur += 4;
	for (uint16_t i = 0; i < an; i++) {
		cur = dns_skip_name(rx, (size_t)rxlen, (size_t)cur);
		if (cur < 0 || cur + 10 > rxlen) return 0;
		uint16_t rtype = rd16(rx + cur);
		uint16_t rclass = rd16(rx + cur + 2);
		uint16_t rdlen = rd16(rx + cur + 8);
		cur += 10;
		if (cur + rdlen > rxlen) return 0;
		if (rtype == 1 && rclass == 1 && rdlen == 4) {
			uint32_t ip;
			memcpy(&ip, rx + cur, 4);
			if (is_public4(ip)) {
				*out_ip = ip;
				return 1;
			}
		}
		cur += rdlen;
	}
	return 0;
}

static int resolve_host(const char *host, const char *overwrite_ip,
                        const char *wan_ip, const char *wan_dev,
                        const char **dns_list, int dns_count,
                        int timeout_ms, uint32_t *out_ip) {
	struct in_addr in;
	if (overwrite_ip && overwrite_ip[0] && inet_pton(AF_INET, overwrite_ip, &in) == 1) {
		*out_ip = in.s_addr;
		return 1;
	}
	if (inet_pton(AF_INET, host, &in) == 1) {
		*out_ip = in.s_addr;
		return 1;
	}

	/* 1. Try system resolver first; accept if real public IPv4 */
	struct addrinfo hints, *res = NULL;
	memset(&hints, 0, sizeof(hints));
	hints.ai_family = AF_INET;
	hints.ai_socktype = SOCK_DGRAM;
	uint32_t non_fake_fallback = 0;
	if (getaddrinfo(host, NULL, &hints, &res) == 0 && res) {
		for (struct addrinfo *p = res; p; p = p->ai_next) {
			struct sockaddr_in *sin = (struct sockaddr_in *)p->ai_addr;
			uint32_t ip = sin->sin_addr.s_addr;
			if (is_public4(ip)) {
				*out_ip = ip;
				freeaddrinfo(res);
				return 1;
			}
			uint32_t h = ntohl(ip);
			uint8_t o0 = (uint8_t)((h >> 24) & 0xFF);
			uint8_t o1 = (uint8_t)((h >> 16) & 0xFF);
			if (!non_fake_fallback && !(o0 == 198 && (o1 == 18 || o1 == 19)))
				non_fake_fallback = ip;
		}
		freeaddrinfo(res);
	}

	/* 2. Bypass Fake-IP via direct WAN UDP DNS queries */
	const char *defaults[] = { "223.5.5.5", "119.29.29.29" };
	const char **servers = dns_count > 0 ? dns_list : defaults;
	int server_count = dns_count > 0
		? dns_count
		: (int)(sizeof(defaults) / sizeof(defaults[0]));

	for (int i = 0; i < server_count; i++) {
		if (query_dns_a_direct(host, servers[i], wan_ip, wan_dev, timeout_ms, out_ip))
			return 1;
	}

	if (non_fake_fallback) {
		*out_ip = non_fake_fallback;
		return 1;
	}
	return 0;
}

static int parse_addr_attr(const uint8_t *v, uint16_t len, int is_xor, addr4_t *out) {
	if (len != 8 || v[0] != 0 || v[1] != 1) return 0;
	uint16_t port = rd16(v + 2);
	uint32_t ip_h = rd32(v + 4);
	if (is_xor) {
		port ^= (uint16_t)(STUN_MAGIC_COOKIE >> 16);
		ip_h ^= STUN_MAGIC_COOKIE;
	}
	out->ip = htonl(ip_h);
	out->port = port;
	out->valid = 1;
	return 1;
}

/* NOTE: Error Responses (including 420) are not decoded; they currently count as invalid responses. */
/* NOTE: XOR-MAPPED-ADDRESS is not yet mandatory-validated; legacy MAPPED-ADDRESS fallback is retained. */
/* NOTE: OTHER-ADDRESS is not yet mandatory-validated; legacy CHANGED-ADDRESS fallback is retained. */
static int parse_stun_resp(const uint8_t *buf, size_t len, const uint8_t tid[12], stun_resp_t *out) {
	memset(out, 0, sizeof(*out));
	if (len < 20) return 0;
	if (rd16(buf) != STUN_BINDING_RESP) return 0;
	if (rd32(buf + 4) != STUN_MAGIC_COOKIE) return 0;
	if (memcmp(buf + 8, tid, 12) != 0) return 0;
	size_t msg_len = rd16(buf + 2);
	size_t end = 20 + msg_len;
	if ((msg_len & 3) || end != len) return 0;

	for (size_t i = 20; i + 4 <= end;) {
		uint16_t t = rd16(buf + i);
		uint16_t n = rd16(buf + i + 2);
		i += 4;
		size_t padded = ((size_t)n + 3) & ~(size_t)3;
		if (i + padded > end) return 0;
		/* RFC 8489: unknown comprehension-required attributes
		 * are rejected; optional ones are ignored.
		 */
		if (t < 0x8000 &&
		    t != ATTR_XOR_MAPPED && t != ATTR_MAPPED_ADDR &&
		    t != ATTR_OTHER_ADDR && t != ATTR_CHANGED_ADDR &&
		    t != ATTR_RESP_ORIGIN)
			return 0;
		addr4_t a;
		memset(&a, 0, sizeof(a));
		if (t == ATTR_XOR_MAPPED) {
			if (parse_addr_attr(buf + i, n, 1, &a)) out->mapped = a;
		} else if (t == ATTR_MAPPED_ADDR && !out->mapped.valid) {
			if (parse_addr_attr(buf + i, n, 0, &a)) out->mapped = a;
		} else if (t == ATTR_OTHER_ADDR) {
			if (parse_addr_attr(buf + i, n, 0, &a)) out->other = a;
		} else if (t == ATTR_CHANGED_ADDR && !out->other.valid) {
			if (parse_addr_attr(buf + i, n, 0, &a)) out->other = a;
		} else if (t == ATTR_RESP_ORIGIN) {
			if (!parse_addr_attr(buf + i, n, 0, &a)) return 0;
			out->response_origin = a;
		}
		i += padded;
	}
	return out->mapped.valid;
}

/*
 * match_mode:
 *   0: exact match from_ip == expect_ip && from_port == expect_port
 *   1: changed IP & port (from_ip != expect_ip && from_port != expect_port)
 *   2: same IP, different port (from_ip == expect_ip && from_port != expect_port)
 */
/* NOTE: sendto/poll/recv errors are still collapsed into timeout/invalid-response outcomes. */
static int stun_request(int fd, uint32_t dest_ip, uint16_t dest_port,
                        uint8_t change_flags, int match_mode,
                        uint32_t expect_ip, uint16_t expect_port,
                        int timeout_ms, stun_resp_t *out) {
	uint8_t pkt[32];
	uint8_t tid[12];
	if (!fill_random(tid, sizeof(tid))) return STUN_REQ_PARSE_FAILED;

	size_t attr_len = change_flags ? 8 : 0;
	size_t request_len = 20 + attr_len;
	wr16(pkt + 0, STUN_BINDING_REQ);
	wr16(pkt + 2, (uint16_t)attr_len);
	wr32(pkt + 4, STUN_MAGIC_COOKIE);
	memcpy(pkt + 8, tid, 12);
	if (change_flags) {
		wr16(pkt + 20, ATTR_CHANGE_REQ);
		wr16(pkt + 22, 4);
		pkt[24] = 0;
		pkt[25] = 0;
		pkt[26] = 0;
		pkt[27] = change_flags;
	}

	struct sockaddr_in dest;
	memset(&dest, 0, sizeof(dest));
	dest.sin_family = AF_INET;
	dest.sin_addr.s_addr = dest_ip;
	dest.sin_port = htons(dest_port);

	int from_unexpected = 0;
	int parse_failed = 0;

	uint8_t rx[2048];
	for (int attempt = 0; attempt < STUN_MAX_REQUESTS; attempt++) {
		ssize_t sent;
		do {
			sent = sendto(fd, pkt, request_len, 0, (struct sockaddr *)&dest, sizeof(dest));
		} while (sent < 0 && errno == EINTR);
		if (sent != (ssize_t)request_len) return STUN_REQ_TIMEOUT;

		/* The final request waits Rm times the initial RTO for its response. */
		int wait_ms = attempt == STUN_MAX_REQUESTS - 1
			? timeout_ms * STUN_RM
			: timeout_ms * (1 << attempt);
		int64_t now = monotonic_ms();
		if (now < 0) return STUN_REQ_TIMEOUT;
		int64_t deadline = now + wait_ms;

		for (;;) {
			now = monotonic_ms();
			if (now < 0) return STUN_REQ_TIMEOUT;
			int64_t remaining = deadline - now;
			if (remaining <= 0) break;

			struct pollfd pfd = { .fd = fd, .events = POLLIN };
			int pr = poll(&pfd, 1, (int)remaining);
			if (pr < 0) {
				if (errno == EINTR) continue;
				break;
			}
			if (pr == 0 || !(pfd.revents & POLLIN)) break;

			struct sockaddr_in from;
			struct iovec iov = { .iov_base = rx, .iov_len = sizeof(rx) };
			union {
				struct cmsghdr align;
				char buf[CMSG_SPACE(sizeof(struct in_pktinfo))];
			} control;
			struct msghdr msg = {
				.msg_name = &from,
				.msg_namelen = sizeof(from),
				.msg_iov = &iov,
				.msg_iovlen = 1,
				.msg_control = control.buf,
				.msg_controllen = sizeof(control.buf)
			};
			ssize_t n = recvmsg(fd, &msg, 0);
			if (n < 0) {
				if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)
					continue;
				break;
			}
			if (n < 20 || rd32(rx + 4) != STUN_MAGIC_COOKIE ||
			    memcmp(rx + 8, tid, sizeof(tid)) != 0)
				continue;
			if (rd16(rx) != STUN_BINDING_RESP) {
				if (from.sin_addr.s_addr != dest_ip || ntohs(from.sin_port) != dest_port) {
					from_unexpected = 1;
					continue;
				}
				return STUN_REQ_PARSE_FAILED;
			}

			uint32_t local_ip = 0;
			int local_ip_valid = 0;
#ifdef IP_PKTINFO
			if (!(msg.msg_flags & MSG_CTRUNC)) {
				for (struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg); cmsg;
				     cmsg = CMSG_NXTHDR(&msg, cmsg)) {
					if (cmsg->cmsg_level == IPPROTO_IP &&
					    cmsg->cmsg_type == IP_PKTINFO &&
					    cmsg->cmsg_len >= CMSG_LEN(sizeof(struct in_pktinfo))) {
						const struct in_pktinfo *pktinfo =
							(const struct in_pktinfo *)CMSG_DATA(cmsg);
						local_ip = pktinfo->ipi_addr.s_addr;
						local_ip_valid = (local_ip != htonl(INADDR_ANY));
						break;
					}
				}
			}
#endif

			uint32_t fip = from.sin_addr.s_addr;
			uint16_t fport = ntohs(from.sin_port);
			switch(match_mode) {
				case 0:
					if (fip != expect_ip || fport != expect_port) {
						from_unexpected = 1;
						continue;
					}
					break;
				case 1:
					if (fip == expect_ip || fport == expect_port) {
						from_unexpected = 1;
						continue;
					}
					break;
				case 2:
					if (fip != expect_ip || fport == expect_port) {
						from_unexpected = 1;
						continue;
					}
					break;
				default:
					return STUN_REQ_PARSE_FAILED;
			}
			from_unexpected = 0;

			/* NOTE: RESPONSE-ORIGIN is currently allowed to be missing; it is compared only if present. */
			if (parse_stun_resp(rx, (size_t)n, tid, out) &&
			    (!out->response_origin.valid ||
			     (out->response_origin.ip == fip &&
			      out->response_origin.port == fport))) {
				struct sockaddr_in local_addr;
				socklen_t local_len = sizeof(local_addr);
				if (getsockname(fd, (struct sockaddr *)&local_addr, &local_len) == 0) {
					out->local.ip = local_ip_valid ? local_ip : local_addr.sin_addr.s_addr;
					out->local.port = ntohs(local_addr.sin_port);
					out->local.valid = out->local.ip != htonl(INADDR_ANY) &&
					                   out->local.port != 0;
				}
				return STUN_REQ_OK;
			}

			parse_failed = 1;
		}
	}

	if (parse_failed)
		return STUN_REQ_PARSE_FAILED;

	if (from_unexpected)
		return STUN_REQ_FROM_MISMATCH;

	return STUN_REQ_TIMEOUT;
}

static const char *mapping_behavior_name(mapping_behavior_t behavior) {
	switch (behavior) {
	case MAPPING_BEHAVIOR_UNSUPPORTED_SERVER: return "UnsupportedServer";
	case MAPPING_BEHAVIOR_DIRECT: return "Direct";
	case MAPPING_BEHAVIOR_ENDPOINT_INDEPENDENT: return "EndpointIndependent";
	case MAPPING_BEHAVIOR_ADDRESS_DEPENDENT: return "AddressDependent";
	case MAPPING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT: return "AddressAndPortDependent";
	case MAPPING_BEHAVIOR_FAIL: return "Fail";
	case MAPPING_BEHAVIOR_UNKNOWN:
	default: return "Unknown";
	}
}

static const char *filtering_behavior_name(filtering_behavior_t behavior) {
	switch (behavior) {
	case FILTERING_BEHAVIOR_UNSUPPORTED_SERVER: return "UnsupportedServer";
	case FILTERING_BEHAVIOR_ENDPOINT_INDEPENDENT: return "EndpointIndependent";
	case FILTERING_BEHAVIOR_ADDRESS_DEPENDENT: return "AddressDependent";
	case FILTERING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT: return "AddressAndPortDependent";
	case FILTERING_BEHAVIOR_NONE: return "None";
	case FILTERING_BEHAVIOR_UNKNOWN:
	default: return "Unknown";
	}
}

static void make_nat_note(mapping_behavior_t mapping, filtering_behavior_t filtering,
                            char *out, size_t out_sz) {
	static const char *const nat_names[3][3] = {
		{ "NAT1（全锥形）", "NAT2（受限锥形）", "NAT3（端口受限锥形）" },
		{ "NAT4", "NAT5", "NAT6" },
		{ "NAT7", "NAT8", "NAT9（对称形）" }
	};
	int map_index = -1, filter_index = -1;
	const char *map_note, *filter_note;

	if (!out || !out_sz) return;
	out[0] = '\0';

	switch (mapping) {
	case MAPPING_BEHAVIOR_ENDPOINT_INDEPENDENT:
		map_index = 0;
		map_note = "映射与目的 IP 地址及端口无关";
		break;
	case MAPPING_BEHAVIOR_ADDRESS_DEPENDENT:
		map_index = 1;
		map_note = "映射取决于目的 IP 地址";
		break;
	case MAPPING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT:
		map_index = 2;
		map_note = "映射取决于目的 IP 地址及端口";
		break;
	case MAPPING_BEHAVIOR_UNSUPPORTED_SERVER:
		map_note = "服务器不支持映射行为测试";
		break;
	case MAPPING_BEHAVIOR_FAIL:
		map_note = "映射行为测试失败";
		break;
	case MAPPING_BEHAVIOR_DIRECT:
		map_note = "本次 UDP 探测未观察到地址或端口转换";
		break;
	case MAPPING_BEHAVIOR_UNKNOWN:
	default:
		map_note = "映射行为未知";
		break;
	}

	switch (filtering) {
	case FILTERING_BEHAVIOR_ENDPOINT_INDEPENDENT:
		filter_index = 0;
		filter_note = "允许来自任意 IP 地址和端口的数据包";
		break;
	case FILTERING_BEHAVIOR_ADDRESS_DEPENDENT:
		filter_index = 1;
		filter_note = "仅允许来自此前通信过的目的 IP 地址的数据包";
		break;
	case FILTERING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT:
		filter_index = 2;
		filter_note = "仅允许来自此前通信过的目的 IP 地址及端口的数据包";
		break;
	case FILTERING_BEHAVIOR_UNSUPPORTED_SERVER:
		filter_note = "服务器不支持过滤行为测试";
		break;
	case FILTERING_BEHAVIOR_NONE:
		filter_note = "过滤行为测试不适用（仅适用于 UDP）";
		break;
	case FILTERING_BEHAVIOR_UNKNOWN:
	default:
		filter_note = "过滤行为未知";
		break;
	}

	if (mapping == MAPPING_BEHAVIOR_DIRECT) {
		snprintf(out, out_sz, "Direct（无 NAT）：%s；过滤行为：%s",
		         map_note, filter_note);
	} else if (map_index >= 0 && filter_index >= 0) {
		snprintf(out, out_sz, "%s：%s；%s",
		         nat_names[map_index][filter_index], map_note, filter_note);
	} else {
		snprintf(out, out_sz, "映射行为：%s；过滤行为：%s",
		         map_note, filter_note);
	}
}

static void print_result(int ok, const char *server, uint16_t port,
                         const char *resolved_ip, const char *public_ip, uint16_t public_port,
                         mapping_behavior_t mapping, filtering_behavior_t filtering, const char *code,
                         const char *note, const char *error) {
	printf("{\"ok\":%s,\"server\":", ok ? "true" : "false");
	json_escape(server);
	printf(",\"port\":%u", (unsigned)port);
	if (resolved_ip && resolved_ip[0]) {
		printf(",\"resolved_ip\":");
		json_escape(resolved_ip);
	}
	if (public_ip && public_ip[0]) {
		printf(",\"public_ip\":");
		json_escape(public_ip);
		printf(",\"public_port\":%u", (unsigned)public_port);
	}
	printf(",\"mapping_behavior\":");
	json_escape(mapping_behavior_name(mapping));
	printf(",\"filtering_behavior\":");
	json_escape(filtering_behavior_name(filtering));
	if (code && code[0]) {
		printf(",\"code\":");
		json_escape(code);
	}
	if (note && note[0]) {
		printf(",\"note\":");
		json_escape(note);
	}
	if (error && error[0]) {
		printf(",\"error\":");
		json_escape(error);
	}
	printf("}\n");
}

static int parse_port(const char *s, uint16_t *port, int allow_zero) {
	char *end = NULL;
	unsigned long value;
	if (!s || !*s) return 0;
	for (const unsigned char *p = (const unsigned char *)s; *p; p++)
		if (*p < '0' || *p > '9') return 0;
	errno = 0;
	value = strtoul(s, &end, 10);
	if (errno || !end || *end || value > 65535 || (!allow_zero && value == 0))
		return 0;
	*port = (uint16_t)value;
	return 1;
}

static const char *maofan_stun_help(void) {
	const char *help =
		"Usage:\n"
		" maofan-stun [options] [server] [port]\n"
		"\n"
		"Options:\n"
		" -b <addr>            local WAN IPv4 address to bind UDP sockets\n"
		" -i <interface>       network interface for WAN-bound UDP sockets\n"
		" -l <port>            local UDP port for NAT tests (default: 0, automatic)\n"
		" -a <addr>            override the STUN server IPv4 address\n"
		" -d <addr>            DNS server IPv4 address (repeatable, max 4)\n"
		"                       (default: 223.5.5.5, 119.29.29.29)\n"
		" -t <milliseconds>    initial RTO (500-5000 ms, default: 1500)\n"
		" -V                   show version\n"
		" -H, --help           display this help and exit\n"
		"\n"
		"Arguments:\n"
		" [server]             STUN server hostname or IPv4 address\n"
		"                       (default: stun6.gou.fan)\n"
		" [port]               STUN server UDP port (default: 3478)\n";

	return help;
}

int main(int argc, char **argv) {
	const char *server = "stun6.gou.fan";
	uint16_t server_port = 3478;
	const char *wan_ip = NULL;
	const char *wan_dev = NULL;
	uint16_t local_port = 0;
	const char *overwrite_ip = NULL;
	const char *dns_list[4];
	int dns_count = 0;
	int timeout_ms = 1500;

	static const struct option long_options[] = {
		{ "help", no_argument, NULL, 'H' },
		{ NULL, 0, NULL, 0 }
	};

	int opt;
	while ((opt = getopt_long(argc, argv, "b:i:l:a:d:t:VH", long_options, NULL)) != -1) {
		switch (opt) {
			case 'b': {
				struct in_addr addr;
				if (inet_pton(AF_INET, optarg, &addr) != 1) {
					fprintf(stderr, "Invalid WAN IPv4 address: %s\n", optarg);
					return 2;
				}
				wan_ip = optarg;
				break;
			}
			case 'i': wan_dev = optarg; break;
			case 'l': {
				if (!parse_port(optarg, &local_port, 1)) {
					fprintf(stderr, "Invalid local port: %s\n", optarg);
					return 2;
				}
				break;
			}
			case 'a': {
				struct in_addr addr;
				if (inet_pton(AF_INET, optarg, &addr) != 1) {
					fprintf(stderr, "Invalid STUN server IPv4 override: %s\n", optarg);
					return 2;
				}
				overwrite_ip = optarg;
				break;
			}
			case 'd': {
				struct in_addr addr;
				if (dns_count == 4) {
					fprintf(stderr, "Too many DNS servers (maximum 4)\n");
					return 2;
				}
				if (inet_pton(AF_INET, optarg, &addr) != 1) {
					fprintf(stderr, "Invalid DNS server IPv4 address: %s\n", optarg);
					return 2;
				}
				dns_list[dns_count++] = optarg;
				break;
			}
			case 't': {
				uint16_t rto;
				if (!parse_port(optarg, &rto, 0) || rto < 500 || rto > 5000) {
					fprintf(stderr, "Invalid initial RTO: %s\n", optarg);
					return 2;
				}
				timeout_ms = rto;
				break;
			}
			case 'V':
				printf("maofan-stun %s\n", MAOFAN_STUN_VER);
				return 0;
			case 'H':
				printf("%s", maofan_stun_help());
				return 0;
			default:
				fprintf(stderr, "%s", maofan_stun_help());
				return 2;
		}
	}

	if (argc - optind > 2) {
		fprintf(stderr, "Too many positional arguments\n");
		return 2;
	}
	switch (argc - optind) {
		case 1:
			server = argv[optind];
			break;
		case 2:
			server = argv[optind];
			if (!parse_port(argv[optind + 1], &server_port, 0)) {
				fprintf(stderr, "Invalid server port: %s\n", argv[optind + 1]);
				return 2;
			}
			break;
	}

	mapping_behavior_t mapping_behavior = MAPPING_BEHAVIOR_UNKNOWN;
	filtering_behavior_t filtering_behavior = FILTERING_BEHAVIOR_UNKNOWN;

	/* Resolve Server IPv4 Address */
	uint32_t ip1 = 0;
	if (!resolve_host(server, overwrite_ip, wan_ip, wan_dev, dns_list, dns_count, timeout_ms, &ip1)) {
		print_result(0, server, server_port, NULL, NULL, 0,
		             mapping_behavior, filtering_behavior, "DnsFailed",
		             "STUN 服务器无可用 IPv4 解析", "STUN 服务器无可用 IPv4 解析");
		return 1;
	}
	char ip1_str[INET_ADDRSTRLEN];
	inet_ntop(AF_INET, &ip1, ip1_str, sizeof(ip1_str));

	/* Use one UDP socket for Binding Test and both Mapping and Filtering Behavior Tests. */
	int fd = create_bound_udp(wan_ip, wan_dev, local_port);
	if (fd < 0) {
		print_result(0, server, server_port, ip1_str, NULL, 0,
		             mapping_behavior, filtering_behavior, "BindFailed",
		             "无法绑定 WAN 出口 UDP 套接字", "无法绑定 WAN 出口 UDP 套接字");
		return 1;
	}
	if (!enable_pktinfo(fd)) {
		close(fd);
		print_result(0, server, server_port, ip1_str, NULL, 0,
		             mapping_behavior, filtering_behavior, "PktInfoFailed",
		             "无法启用 UDP 目的地址信息", "无法设置 IP_PKTINFO");
		return 1;
	}

	/* Test I: Binding Test: => [MAPPED-ADDRESS, OTHER-ADDRESS] */
	stun_resp_t result_bind;
	stun_request_status_t status_bind = stun_request(fd, ip1, server_port, 0, 0, ip1, server_port, timeout_ms, &result_bind);
	if (status_bind != STUN_REQ_OK) {
		close(fd);
		if (status_bind != STUN_REQ_TIMEOUT) {
			print_result(0, server, server_port, ip1_str, NULL, 0,
			             mapping_behavior, filtering_behavior, "UnsupportedServer",
			             "STUN 服务器返回不兼容", "STUN 服务器返回不兼容");
		} else {
			print_result(0, server, server_port, ip1_str, NULL, 0,
			             mapping_behavior, filtering_behavior, "BindingFailed",
			             "STUN 服务器无响应", "STUN 服务器无响应");
		}
		return 1;
	}

	char pub_str[INET_ADDRSTRLEN];
	inet_ntop(AF_INET, &result_bind.mapped.ip, pub_str, sizeof(pub_str));

	/* Detect Direct Mapping using the actual local destination address. */
	if (!result_bind.local.valid) {
		close(fd);
		print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
		             mapping_behavior, filtering_behavior, "LocalAddressUnavailable",
		             "已获取公网 IPv4，但无法确定 UDP 套接字的本地 IPv4 地址",
		             "无法获取 Binding Response 的 IP_PKTINFO");
		return 1;
	}

	/* Direct Mapping */
	if (result_bind.local.valid &&
	    result_bind.mapped.ip == result_bind.local.ip &&
	    result_bind.mapped.port == result_bind.local.port) {
		mapping_behavior = MAPPING_BEHAVIOR_DIRECT;
	}

	/* OTHER-ADDRESS is required for NAT mapping/filtering behavior tests. */
	if (!result_bind.other.valid || result_bind.other.ip == ip1 || result_bind.other.port == server_port) {
		close(fd);
		print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
		             mapping_behavior, filtering_behavior, "UnsupportedServer",
		             "已获取公网 IPv4；服务器未返回完整探测所需的替代地址",
		             "服务器未返回有效的 OTHER-ADDRESS/CHANGED-ADDRESS");
		return 1;
	}

	/*
	 * Run Filtering Behavior Tests before probing OTHER-ADDRESS. Both tests
	 * send requests to the primary server, so they do not create a mapping
	 * toward the alternate endpoint before the filtering behavior is tested.
	 */
	/* Filtering Behavior Test */
	/* Filtering Test II: CHANGE-REQUEST IP + Port (0x06) */
	stun_resp_t result_filter;
	stun_request_status_t status_filter = stun_request(fd, ip1, server_port, 0x06, 0, result_bind.other.ip, result_bind.other.port, timeout_ms, &result_filter);
	if (status_filter == STUN_REQ_OK) {
		filtering_behavior = FILTERING_BEHAVIOR_ENDPOINT_INDEPENDENT;
	} else if (status_filter != STUN_REQ_TIMEOUT) {
		close(fd);
		print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
		             mapping_behavior, FILTERING_BEHAVIOR_UNSUPPORTED_SERVER, "UnsupportedServer",
		             "STUN 服务器返回不兼容", "STUN 服务器返回不兼容");
		return 1;
	} else {
		/* Filtering Test III: CHANGE-REQUEST Port (0x02) */
		stun_resp_t result_filter2;
		stun_request_status_t status_filter2 = stun_request(fd, ip1, server_port, 0x02, 0, ip1, result_bind.other.port, timeout_ms, &result_filter2);
		if (status_filter2 == STUN_REQ_OK) {
			filtering_behavior = FILTERING_BEHAVIOR_ADDRESS_DEPENDENT;
		} else if (status_filter2 != STUN_REQ_TIMEOUT) {
			close(fd);
			print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
			             mapping_behavior, FILTERING_BEHAVIOR_UNSUPPORTED_SERVER, "UnsupportedServer",
			             "STUN 服务器返回不兼容", "STUN 服务器返回不兼容");
			return 1;
		} else {
			/* A timeout cannot distinguish restrictive filtering from a server that ignores CHANGE-REQUEST. */
			filtering_behavior = FILTERING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT;
		}
	}

	/*
	 * probe OTHER-ADDRESS after Filtering Tests are complete.
	 */
	/* Mapping Behavior Test */
	if (mapping_behavior != MAPPING_BEHAVIOR_DIRECT) {
		/* Mapping Test II: OTHER-ADDRESS, server_port */
		stun_resp_t result_map;
		stun_request_status_t status_map = stun_request(fd, result_bind.other.ip, server_port, 0, 0,
		                                                result_bind.other.ip, server_port, timeout_ms, &result_map);
		if (status_map != STUN_REQ_OK) {
			close(fd);
			if (status_map != STUN_REQ_TIMEOUT) {
				print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
				             MAPPING_BEHAVIOR_UNSUPPORTED_SERVER, filtering_behavior, "UnsupportedServer",
				             "STUN 服务器返回不兼容", "STUN 服务器返回不兼容");
			} else {
				print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
				             MAPPING_BEHAVIOR_FAIL, filtering_behavior, "BindingFailed",
				             "STUN 备用地址无响应", "STUN 备用地址无响应");
			}
			return 1;
		/* Endpoint-Independent Mapping */
		} else if (result_map.mapped.ip == result_bind.mapped.ip &&
		           result_map.mapped.port == result_bind.mapped.port) {
			mapping_behavior = MAPPING_BEHAVIOR_ENDPOINT_INDEPENDENT;
		} else {
			/* Mapping Test III: OTHER-ADDRESS */
			stun_resp_t result_map2;
			stun_request_status_t status_map2 = stun_request(fd, result_bind.other.ip, result_bind.other.port, 0, 0,
			                                                 result_bind.other.ip, result_bind.other.port, timeout_ms, &result_map2);
			if (status_map2 != STUN_REQ_OK) {
				close(fd);
				if (status_map2 != STUN_REQ_TIMEOUT) {
					print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
					             MAPPING_BEHAVIOR_UNSUPPORTED_SERVER, filtering_behavior, "UnsupportedServer",
					             "STUN 服务器返回不兼容", "STUN 服务器返回不兼容");
				} else {
					print_result(0, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
					             MAPPING_BEHAVIOR_FAIL, filtering_behavior, "BindingFailed",
					             "STUN 备用地址无响应", "STUN 备用地址无响应");
				}
				return 1;
			/* Address-Dependent Mapping */
			} else if (result_map2.mapped.ip == result_map.mapped.ip &&
			           result_map2.mapped.port == result_map.mapped.port) {
				mapping_behavior = MAPPING_BEHAVIOR_ADDRESS_DEPENDENT;
			/* Address and Port-Dependent Mapping */
			} else {
				mapping_behavior = MAPPING_BEHAVIOR_ADDRESS_AND_PORT_DEPENDENT;
			}
		}
	}

	close(fd);
	char note[512];
	make_nat_note(mapping_behavior, filtering_behavior, note, sizeof(note));
	print_result(1, server, server_port, ip1_str, pub_str, result_bind.mapped.port,
	             mapping_behavior, filtering_behavior, "Ok",
	             note, NULL);
	return 0;
}
