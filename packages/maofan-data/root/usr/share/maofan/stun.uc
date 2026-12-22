'use strict';
import * as fs from 'fs';
import { cursor } from 'uci';
import { connect } from 'ubus';
import { discover_wans } from './wan.uc';

const STUN_BIN = '/usr/libexec/maofan-stun';

const c = cursor();
const host = trim(c.get('maofan', 'main', 'stun_host') ?? '') || 'stun6.gou.fan';
const port = +(c.get('maofan', 'main', 'stun_port') ?? 3478) || 3478;
const bus = connect();

function ubus_call(obj, method, args) {
	try {
		return bus.call(obj, method, args ?? {}) ?? {};
	} catch (e) {
		return {};
	}
}

function u16(v) {
	return chr((v >> 8) & 255) + chr(v & 255);
}

function n16(s, i) {
	return ord(s, i) * 256 + ord(s, i + 1);
}

function is_ipv4_literal(s) {
	if (type(s) != 'string' || !match(s, /^\d+\.\d+\.\d+\.\d+$/))
		return false;
	for (let p in split(s, '.')) {
		if (+p > 255)
			return false;
	}
	return true;
}

function is_public4(ip) {
	if (!is_ipv4_literal(ip))
		return false;
	let a = map(split(ip, '.'), v => +v);
	let o0 = a[0], o1 = a[1], o2 = a[2];
	if (o0 == 0 || o0 == 10 || o0 == 127 || o0 >= 224)
		return false;
	if (o0 == 100 && o1 >= 64 && o1 <= 127)
		return false;
	if (o0 == 169 && o1 == 254)
		return false;
	if (o0 == 172 && o1 >= 16 && o1 <= 31)
		return false;
	if (o0 == 192 && o1 == 0 && (o2 == 0 || o2 == 2))
		return false;
	if (o0 == 192 && o1 == 88 && o2 == 99)
		return false;
	if (o0 == 192 && o1 == 168)
		return false;
	// 198.18.0.0/15: benchmark / proxy Fake-IP pool
	if (o0 == 198 && (o1 == 18 || o1 == 19))
		return false;
	if (o0 == 198 && o1 == 51 && o2 == 100)
		return false;
	if (o0 == 203 && o1 == 0 && o2 == 113)
		return false;
	return true;
}

// Resolve STUN server domain via public DoH when upstream router hijacks port-53 DNS to Fake-IP.
function query_doh_a(domain) {
	if (!match(domain, /^[A-Za-z0-9.-]{1,253}$/))
		return null;
	let has_curl = fs.access('/usr/bin/curl');
	let has_fetch = fs.access('/bin/uclient-fetch');
	if (!has_fetch && !has_curl)
		return null;
	for (let base in ['https://223.5.5.5/resolve?type=1&name=', 'https://1.12.12.12/resolve?type=1&name=']) {
		let url = base + domain;
		let cmd = has_curl
			? ('/usr/bin/curl -4 -fsS --connect-timeout 2 --max-time 3 "' + url + '" 2>/dev/null')
			: ('/bin/uclient-fetch -4 -qO- -T 3 "' + url + '" 2>/dev/null');
		let p = fs.popen(cmd, 'r');
		if (!p)
			continue;
		let out = p.read(16384) ?? '';
		p.close();
		if (!length(out))
			continue;
		try {
			let data = json(out);
			for (let ans in (data?.Answer ?? [])) {
				if (ans?.type == 1 && is_public4(ans.data))
					return ans.data;
			}
		} catch (e) {}
	}
	return null;
}

function run_native_stun(target_host, target_port, wan_ip, wan_dev, wan_status, forced_ip) {
	if (!match(target_host, /^[A-Za-z0-9.-]{1,253}$/))
		return null;
		let args = [STUN_BIN];
	if (is_ipv4_literal(wan_ip)) {
		push(args, '-b');
		push(args, wan_ip);
	}
	if (is_safe_dev(wan_dev)) {
		push(args, '-i');
		push(args, wan_dev);
	}
	if (forced_ip && is_ipv4_literal(forced_ip)) {
		push(args, '-a');
		push(args, forced_ip);
	} else {
		let dcnt = 0;
		for (let d in (wan_status?.['dns-server'] ?? [])) {
			if (is_public4(d) && dcnt < 2) {
				push(args, '-d');
				push(args, d);
				dcnt++;
			}
		}
	}

	push(args, target_host);
	push(args, '' + target_port);

	let cmd = '';
	for (let i = 0; i < length(args); i++) {
		if (i > 0) cmd += ' ';
		cmd += "'" + args[i] + "'";
	}
	let p = fs.popen(cmd + ' 2>/dev/null', 'r');
	if (!p)
		return null;
	let out = p.read(8192) ?? '';
	p.close();
	if (!length(trim(out)))
		return null;
	try {
		return json(out);
	} catch (e) {
		return null;
	}
}

function probe_via_binary(target_host, target_port, wan_ip, wan_dev, wan_status) {
	let r = run_native_stun(target_host, target_port, wan_ip, wan_dev, wan_status, null);
	if (!r)
		return null;
	// If upstream router hijacks port-53 DNS to Fake-IP, resolve STUN host via DoH and retry
	if (!r.ok && r.code == 'dns_failed' && !is_ipv4_literal(target_host)) {
		let doh_ip = query_doh_a(target_host);
		if (doh_ip) {
			let r2 = run_native_stun(target_host, target_port, wan_ip, wan_dev, wan_status, doh_ip);
			if (r2)
				return r2;
		}
	}
	return r;
}

function legacy_nat_type(mapping, filtering) {
	if (mapping == 'Direct') return 'open';
	if (mapping != 'EndpointIndependent')
		return mapping == 'Unknown' ? 'unknown' : 'symmetric';
	switch (filtering) {
	case 'EndpointIndependent': return 'full-cone';
	case 'AddressDependent': return 'restricted';
	case 'AddressAndPortDependent': return 'port-restricted';
	default: return 'unknown';
	}
}

function probe_single_wan(w, candidates, has_bin, prev_entry) {
	let wan_status = w?.status ?? {};
	let res = {
		server: host,
		port,
		time: time(),
		wan_ip: w?.ip ?? null,
		device: w?.device ?? null,
		type: 'unknown',
		note: '无法完整判定 NAT 类型'
	};
	try {
		if (!w?.up || !res.wan_ip)
			die('上联接口没有可用 IPv4');

		if (!has_bin)
			die('缺少 maofan-stun 工具，请安装或升级 maofan-stun 套件');

		let partial = null;
		let last_err = null;
		let done = false;
		for (let cand in candidates) {
			let r = null;
			let used_method = null;
			if (has_bin) {
				r = probe_via_binary(cand[0], cand[1], res.wan_ip, res.device, wan_status);
				used_method = 'maofan-stun';
			}
			if (!r) {
				last_err = 'STUN 探测进程无输出';
				continue;
			}
			if (r.ok && r.mapping_behavior && r.filtering_behavior) {
				res.actual_server = r.server ?? cand[0];
				res.resolved_ip = r.resolved_ip;
				res.public_ip = r.public_ip;
				res.public_port = r.public_port;
				res.mapping_behavior = r.mapping_behavior;
				res.filtering_behavior = r.filtering_behavior;
				res.type = legacy_nat_type(r.mapping_behavior, r.filtering_behavior);
				res.method = used_method;
				res.note = r.note;
				done = true;
				break;
			}
			if (r.public_ip && !partial) {
				partial = r;
				partial.method = used_method;
			}
			if (r.error)
				last_err = r.error;
		}

		if (!done) {
			if (partial) {
				res.actual_server = partial.server;
				res.resolved_ip = partial.resolved_ip;
				res.public_ip = partial.public_ip;
				res.public_port = partial.public_port;
				res.method = partial.method;
				res.note = partial.note ?? '已获取公网 IPv4，但无法完成 NAT 类型细分';
			} else {
				die(last_err ?? 'STUN 服务器无响应或返回不兼容');
			}
		}
	} catch (e) {
		res.error = '' + e;
	}

	res.time = time();

	// Keep existing valid NAT cache for the same WAN IP if this refresh failed transiently
	if ((res.error || !res.public_ip) && type(prev_entry) == 'object' && !prev_entry.error && prev_entry.public_ip &&
		prev_entry.wan_ip == res.wan_ip && prev_entry.device == res.device && prev_entry.server == res.server) {
		return { entry: prev_entry, preserved: true };
	}
	return { entry: res, preserved: false };
}

let wan_info = discover_wans(c, ubus_call);
let targets = length(wan_info.wans) ? wan_info.wans : [{ name: 'wan', up: false, ip: null, device: null, status: {} }];

let prev_nat = null;
let prev_raw = fs.readfile('/tmp/maofan-nat.json');
if (prev_raw) {
	try { prev_nat = json(prev_raw); } catch (e) {}
}

let has_bin = fs.access(STUN_BIN, 'x');

// Primary: user-configured / stun6.gou.fan:3478; single domestic backup: stun.miwifi.com:3478
let candidates = [[host, port]];
for (let b in [['stun6.gou.fan', 3478], ['stun.miwifi.com', 3478]]) {
	let dup = false;
	for (let ex in candidates) {
		if (lc(ex[0]) == lc(b[0]) && ex[1] == b[1]) {
			dup = true;
			break;
		}
	}
	if (!dup)
		push(candidates, b);
}

let wans_result = {};
let all_preserved = true;
for (let w in targets) {
	let prev_entry = prev_nat?.wans?.[w.name];
	if (!prev_entry && prev_nat && !prev_nat.wans && prev_nat.wan_ip == w.ip && prev_nat.device == w.device)
		prev_entry = prev_nat;
	let out = probe_single_wan(w, candidates, has_bin, prev_entry);
	wans_result[w.name] = out.entry;
	if (!out.preserved)
		all_preserved = false;
}


let primary_name = wan_info.primary?.name ?? targets[0].name;
let main_entry = wans_result[primary_name] ?? wans_result[keys(wans_result)[0]];
if (main_entry?.error || !main_entry?.public_ip) {
	for (let k in keys(wans_result)) {
		let cand = wans_result[k];
		if (!cand.error && cand.public_ip) {
			main_entry = cand;
			break;
		}
	}
}

let result = {
	version: 2,
	server: main_entry.server,
	port: main_entry.port,
	time: main_entry.time,
	wan_ip: main_entry.wan_ip,
	device: main_entry.device,
	type: main_entry.type,
	note: main_entry.note,
	wans: wans_result
};
if (main_entry.actual_server) result.actual_server = main_entry.actual_server;
if (main_entry.resolved_ip) result.resolved_ip = main_entry.resolved_ip;
if (main_entry.public_ip) result.public_ip = main_entry.public_ip;
if (main_entry.public_port != null) result.public_port = main_entry.public_port;
if (main_entry.method) result.method = main_entry.method;
if (main_entry.error) result.error = main_entry.error;
if (main_entry.socket_error) result.socket_error = main_entry.socket_error;

if (!all_preserved) {
	fs.writefile('/tmp/maofan-nat.json.new', sprintf('%J', result));
	fs.rename('/tmp/maofan-nat.json.new', '/tmp/maofan-nat.json');
}
print(result, '\n');
