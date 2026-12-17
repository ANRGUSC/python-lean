"""Recheck the independent Lean file and compare outputs with the pinned sources."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import runpy
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
IDS = {'p002', 'p036', 'p052', 'p053', 'p056'}
THEOREMS = ('triangular_negative', 'triangular_succ', 'power_eq', 'stackPower_negative',
            'stackPower_agrees', 'signum_range', 'even_periodic', 'gcd_eq')
RENDERER = """
open Independent
def observe [ToString α] (x : Except Independent.Error α) : String :=
  match x with
  | .ok v => "ok " ++ toString v
  | .error .valueError => "error ValueError"
  | .error .typeError => "error TypeError"
  | .error .recursionError => "error RecursionError"
"""


def command(pid, args, stack_bound):
    first = str(args[0])
    if pid == 'p002':
        if min(args) <= 0:
            raise ValueError('outside positive gcd domain')
        return f'Except.ok (Independent.gcd {first} {args[1]} (by decide) (by decide))'
    if pid == 'p036':
        return f'triangular ({first})'
    if pid == 'p052':
        if type(args[0]) is bool:
            return f'Independent.isEven (.boolean {first.lower()})'
        return f'Independent.isEven (.integer ({first}))'
    if pid == 'p053':
        return f'stackPower ({first}) ({args[1]}) {stack_bound}'
    if pid == 'p056':
        return f'Except.ok (signum ({first}))'
    raise ValueError(pid)


def run_python(fn, args):
    try:
        value = fn(*args)
        if type(value) not in {int, bool}:
            raise RuntimeError('unexpected result')
        return {'ok': value}
    except (ValueError, RecursionError, TypeError) as exc:
        return {'error': type(exc).__name__}


def run():
    os.chdir(ROOT)
    start = time.perf_counter()
    manifest = json.loads(Path('benchmark/manifest.json').read_text())
    rows = [r for r in manifest['routines'] if r['id'] in IDS and r['split'] == 'dev']
    if sorted(r['id'] for r in rows) != sorted(IDS):
        raise ValueError('missing or repeated manifest rows')
    lean = Path('comparison/Independent.lean').read_bytes()
    lines = [lean.decode(), RENDERER, *[f'#print axioms Independent.{t}' for t in THEOREMS]]
    cases, unsupported = [], []
    stack_bound = sys.getrecursionlimit()
    for row in rows:
        pid = row['id']
        path = Path('.deps/algorithms') / row['file']
        if hashlib.sha256(path.read_bytes()).hexdigest() != row['sha256']:
            raise ValueError(f'source hash mismatch for {pid}')
        fn = runpy.run_path(str(path))[row['name']]
        for args in row['calls']:
            integer = all(type(x) is int for x in args)
            if len(args) != len(row['types']) or not (integer or (pid == 'p052' and type(args[0]) is bool)):
                unsupported.append({'id': pid, 'args': args, 'reason': 'outside full-arity integer domain'})
                continue
            expr = command(pid, args, stack_bound)
            lines.append(f'#eval IO.println ("CASE {len(cases)} " ++ observe ({expr}))')
            cases.append({'id': pid, 'args': args, 'integer': integer, 'python': run_python(fn, args)})
    before_lock = time.perf_counter()
    with open('/tmp/pythonlean-lean.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        acquired = time.perf_counter()
        check = subprocess.run(['lean', '-j1', '--stdin'], input='\n'.join(lines)+'\n', text=True,
                               env=dict(os.environ, LEAN_PATH='.lake/build/lib/lean'),
                               capture_output=True)
        elapsed_lean = time.perf_counter() - acquired
        version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if check.returncode:
        print(check.stdout, check.stderr, file=sys.stderr)
        raise SystemExit(check.returncode)
    for line in check.stdout.splitlines():
        if line.startswith('CASE '):
            _, i, kind, value = line.split()
            result = {kind: json.loads(value) if kind == 'ok' else value}
            case = cases[int(i)]
            case['lean'] = result
            case['match'] = json.dumps(case['python']) == json.dumps(result)
    integers = [c for c in cases if c['integer']]
    if not all('lean' in c for c in cases):
        raise RuntimeError(check.stdout)
    waiting = acquired - before_lock
    output = {
        'method': 'independent hand translation by a separate LLM agent',
        'revision': manifest['revision'],
        'source_sha256': {row['id']: row['sha256'] for row in rows},
        'lean_source_sha256': hashlib.sha256(lean).hexdigest(),
        'lean_version': version, 'python_version': platform.python_version(),
        'stack_bound': stack_bound,
        'theorems_checked': list(THEOREMS),
        'lean_messages': [ln for ln in check.stdout.splitlines() if ln and not ln.startswith('CASE ')],
        'integer_matches': sum(c['match'] for c in integers), 'integer_calls': len(integers),
        'extra_boolean_matches': sum(c['match'] for c in cases if not c['integer']),
        'cases': cases, 'unsupported': unsupported,
        'measurement': {
            'scope': 'one replay of proofs, axiom reports and all output comparisons',
            'lean_seconds': round(elapsed_lean, 4),
            'serialization_wait_seconds': round(waiting, 4),
            'replay_seconds_excluding_lock_wait': round(time.perf_counter() - start - waiting, 4),
            'max_child_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            'python_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'cost': None, 'tokens': None,
        },
    }
    Path('results').mkdir(exist_ok=True)
    Path('results/independent.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps({k: v for k, v in output.items() if k not in ('cases', 'source_sha256')}, indent=2))
    if not all(c['match'] for c in cases):
        raise SystemExit('mismatch')


if __name__ == '__main__':
    run()
