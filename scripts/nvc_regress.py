#!/usr/bin/env python3
"""NVC test/regress runner for forkline. Usage:
  python nvc_regress.py --forkline PATH --regress DIR --out CSV --mode normal|eval|verify [--jobs N] [--timeout S]
Pass criteria (strict, documented in CONFORMANCE.md):
  positive test : exit 0 AND (if gold file) every gold message appears in order in output
  'fail' test   : exit != 0 AND (if gold) gold messages appear
  exit-only     : pass_exit uses only the exit code (looser internal metric; not the official count)
"""
import zlib, argparse, csv, os, re, subprocess, sys, tempfile, time, shutil
from concurrent.futures import ThreadPoolExecutor

SKIP_FLAGS = ['2019', 'vhpi', 'verilog', 'mixed', 'psl', 'cover', 'wave', 'gtkw', 'tcl', 'plugin', 'shell', 'dump-arrays', 'seed', 'shuffle', 'per-file', 'export', 'covdb']
def parse_testlist(reg):
    out = []
    for ln in open(os.path.join(reg, 'testlist.txt'), encoding='utf8', errors='replace'):
        t = re.sub(r'#.*$', '', ln).strip()
        if not t: continue
        p = t.split(None, 1)
        if len(p) < 2: continue
        out.append((p[0], p[1]))
    return out

def norm_msg(s):
    return re.sub(r'\s+', ' ', s).strip()

def gold_ok(goldpath, text):
    try:
        gl = [norm_msg(re.sub(r'^\s*\d+\s*\w*\+\d+:\s*', '', l)) for l in open(goldpath, encoding='utf8', errors='replace').read().splitlines() if l.strip()]
    except Exception:
        return None
    # forkline lines: "** Level: msg (@ t)"  -> extract msg
    msgs = []
    for l in text.splitlines():
        m = re.match(r'\*\* \w+: (.*?)(?: \(@ .*\))?\s*$', l.strip())
        msgs.append(norm_msg(m.group(1) if m else l))
    i = 0
    for g in gl:
        g2 = g.rstrip('.')
        while i < len(msgs) and g2 not in msgs[i]:
            i += 1
        if i >= len(msgs): return False
        i += 1
    return True

def signature(text, exitcode):
    m = re.search(r'panicked at ([^\r\n]+)', text)
    if m: return 'PANIC', 'panic ' + re.sub(r':\d+:\d+$', '', m.group(1))[-80:]
    m = re.search(r'error\[(E_[A-Z0-9_]+)\]: ([^\r\n]*)', text)
    if m:
        msg = re.sub(r'`[^`]*`', '`X`', m.group(2))[:90]
        msg = re.sub(r'\d+', 'N', msg)
        code = m.group(1)
        cat = 'PARSE' if code.startswith('E_PARSE') or code.startswith('E_LEX') else 'SEMA'
        low = (code + ' ' + msg).lower()
        if 'unsupported' in low or 'not supported' in low or 'not yet' in low or 'unimplemented' in low: cat = 'UNSUPPORTED'
        return cat, code + ': ' + msg
    m = re.search(r'unsupported[^\r\n]{0,100}|not (?:yet )?(?:supported|implemented)[^\r\n]{0,100}', text, re.I)
    if m: return 'UNSUPPORTED', m.group(0)[:100]
    m = re.search(r'\*\* (Error|Failure|Fatal)[^:]*: ([^\r\n]*)', text)
    if m:
        msg = re.sub(r'\(@ [^)]*\)', '', m.group(2)); msg = re.sub(r'\d+', 'N', msg).strip()[:80]
        return 'RESULT', m.group(1) + ': ' + msg
    if exitcode not in (0, 1): return 'CRASH', 'exit %s' % exitcode
    return 'RESULT', 'exit %s no message' % exitcode

def forkline_has_flag(forkline, flag):
    """Probe `sim --help`, then `--help`, once. True if *flag* is advertised."""
    chunks = []
    for argv in ([forkline, "sim", "--help"], [forkline, "--help"]):
        try:
            p = subprocess.run(argv, capture_output=True, timeout=15)
            chunks.append((p.stdout + b"\n" + p.stderr).decode("utf8", "replace"))
        except (OSError, subprocess.TimeoutExpired):
            continue
    text = "\n".join(chunks)
    return re.search(r"(^|[\s,/])" + re.escape(flag) + r"(?:[\s,=]|$)", text) is not None

def run_one(args, name, flags, mode):
    reg = args.regress
    vhd = os.path.join(reg, name + '.vhd')
    fl = flags.split(',')
    fkeys = [f.split('=')[0] for f in fl]
    is_fail = 'fail' in fkeys
    skipk = [k for k in SKIP_FLAGS if k in fkeys]
    wd = tempfile.mkdtemp(prefix='nvc_' + name + '_', dir=args.work)
    stop = '10ms'
    for f in fl:
        if f.startswith('stop='): stop = f.split('=', 1)[1]
    cmd = [args.forkline, 'sim', '--top', name, '--stop', stop, vhd]
    if 'relaxed' in fkeys and getattr(args, 'supports_relaxed', False):
        cmd.append('--relaxed')
    if mode == 'verify': cmd.insert(2, '--verify-vm')
    env = dict(os.environ)
    if mode == 'eval': env['FORKLINE_EVAL_ONLY'] = '1'
    t0 = time.time(); timeout = False
    try:
        p = subprocess.run(cmd, cwd=wd, env=env, capture_output=True, timeout=args.timeout)
        code = p.returncode; text = (p.stdout + b'\n' + p.stderr).decode('utf8', 'replace')
    except subprocess.TimeoutExpired as e:
        timeout = True; code = -999; text = ((e.stdout or b'') + b'\n' + (e.stderr or b'')).decode('utf8', 'replace')
    ms = int((time.time() - t0) * 1000)
    shutil.rmtree(wd, ignore_errors=True)
    goldp = os.path.join(reg, 'gold', name + '.txt')
    has_gold = 'gold' in fkeys or any(k.startswith('gold') for k in fkeys)
    g = gold_ok(goldp, text) if (has_gold and os.path.exists(goldp)) else None
    exit_pass = (code != 0 and not timeout) if is_fail else (code == 0)
    # crash: abnormal exit code (not 0/1)
    crashed = (not timeout) and code not in (0, 1, 2)
    strict = exit_pass and (g is not False)
    if timeout: status, cat, sig = 'TIMEOUT', 'TIMEOUT', 'timeout %ss' % args.timeout
    elif strict: status, cat, sig = 'PASS', '', ''
    else:
        status = 'FAIL'
        if crashed:
            cat, sig = signature(text, code)
            if cat not in ('PANIC',): cat, sig = 'CRASH', 'exit %s' % code
        elif is_fail and code == 0: cat, sig = 'RESULT', 'expected failure but exit 0'
        elif exit_pass and g is False: cat, sig = 'GOLD', 'gold output mismatch'
        else: cat, sig = signature(text, code)
    # normalise simulation lines for divergence comparison
    nt = re.sub(r'(total|sim|cow)=[^,)]*', r'\1=_', text)
    nt = re.sub(r'vm=\d+/\d+ procs, ', '', nt)
    return dict(name=name, flags=flags, mode=mode, scope='skipflag:' + '+'.join(skipk) if skipk else 'core', status=status, exit=code,
                exit_pass=int(exit_pass), gold=('' if g is None else int(g)), category=cat, signature=sig, ms=ms, outhash=zlib.crc32(nt.encode('utf8','replace')))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--forkline', required=True); ap.add_argument('--regress', required=True)
    ap.add_argument('--out', required=True); ap.add_argument('--mode', default='normal')
    ap.add_argument('--jobs', type=int, default=6); ap.add_argument('--timeout', type=int, default=30)
    ap.add_argument('--limit', type=int, default=0)
    args = ap.parse_args()
    args.forkline = os.path.abspath(args.forkline); args.regress = os.path.abspath(args.regress)
    args.work = os.path.join(os.path.dirname(os.path.abspath(args.out)), 'work_' + args.mode); os.makedirs(args.work, exist_ok=True)
    args.supports_relaxed = forkline_has_flag(args.forkline, '--relaxed')
    print('forkline --relaxed:', 'yes' if args.supports_relaxed else 'no (omitting)')
    tl = [(n, f) for n, f in parse_testlist(args.regress) if os.path.exists(os.path.join(args.regress, n + '.vhd'))]
    if args.limit: tl = tl[:args.limit]
    with ThreadPoolExecutor(args.jobs) as ex:
        rows = list(ex.map(lambda t: run_one(args, t[0], t[1], args.mode), tl))
    with open(args.out, 'w', newline='', encoding='utf8') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
    core = [r for r in rows if r['scope'] == 'core']
    print('mode', args.mode, 'total', len(rows), 'pass', sum(r['status'] == 'PASS' for r in rows), 'core', len(core), 'core pass', sum(r['status'] == 'PASS' for r in core))

if __name__ == '__main__': main()


