#!/usr/bin/env python3
"""Rebuild the Ward supplement and audit its public theorems. See README.md."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'formal'), str(ROOT / 'paper')]
import receipt
import score

AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
MODULES = {
    'Mixing': ('WardMixing', 'necessary pivot sufficient vanishing pointwise incompatible'),
    'SmearedWard': ('SmearedWard', 'bare mixed_smooth denominator localWard shift tested '
                    'word_eq correlation smooth_word word_far separated'),
    'WickBridge': ('WickBridge', 'bilinear_coefficient variation_minus current_coefficient supercurrent'),
    'LatticeTest': ('SmearedWard', 'residual_eq common_mixing fixed_profiles'),
}


def run(cmd, cwd, env, capture=False):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stderr=subprocess.STDOUT,
                       stdout=subprocess.PIPE if capture else None)
    if p.returncode:
        if capture:
            print(p.stdout[-6000:], file=sys.stderr)
        sys.exit(f"exit {p.returncode}: {' '.join(map(str, cmd))}")
    return p.stdout if capture else ''


def require(value, message):
    if not value:
        sys.exit(message)


def audit(text, names):
    lines = ' '.join(text.split())
    found = {}
    for n in re.findall(r"'([^']+)' does not depend on any axioms", lines):
        require(n not in found, f'duplicate report for {n}')
        found[n] = set()
    for n, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", lines):
        require(n not in found, f'duplicate report for {n}')
        found[n] = set(re.split(r',\s*', ax))
    require(set(found) == set(names), f'unexpected coverage: {set(found) ^ set(names)}')
    for n, ax in found.items():
        require(ax <= AXIOMS, f'{n}: unexpected axioms {ax - AXIOMS}')
    return {n: sorted(found[n]) for n in names}


def replay(checker, module, names, project, env):
    text = run([checker, '-v', module], project, env, True)
    count = re.search(r'^checked ([1-9][0-9]*) declarations$', text, re.M)
    require(count, f'{module}: no replay count')
    added = set(re.findall(r'^adding thmDecl (\S+)$', text, re.M))
    require(set(names) <= added, f'{module}: missing {set(names) - added}')
    require('adding axiomDecl ' not in text, f'{module}: axiom declaration')
    print(f'{module}: second checker replayed {count[1]} declarations', flush=True)
    return int(count[1])


def closure(checker, names, project, env):
    with subprocess.Popen([checker, *names], cwd=project, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        lines = []
        for line in proc.stdout:
            lines.append(line)
            if line.startswith('verified '):
                print(line.rstrip(), flush=True)
        if proc.wait():
            sys.exit(''.join(lines)[-5000:])
    report = check_closure(''.join(lines), names)
    print(f"Verified {len(report['replayed'])} modules, "
          f"{sum(report['replayed'].values())} declaration additions, "
          f"{len(report['excluded'])} unsafe recursion helpers excluded", flush=True)
    return report


def check_closure(output, names):
    summary = re.search(r'^closed (\d+) modules (\d+) declarations$', output, re.M)
    require(summary, 'no closure replay summary')
    verified = {m: int(k) for m, k in re.findall(r'^verified (\S+) (\d+)$', output, re.M)}
    require(set(names) <= set(verified), 'missing a root module')
    require((len(verified), sum(verified.values())) == tuple(map(int, summary.groups())),
            'inconsistent replay counts')
    required = {(m, t) for m in names for t in names[m]}
    checked = set(re.findall(r'^theorem (\S+) (\S+)$', output, re.M))
    require(required <= checked, f'missing theorem in replay: {required - checked}')
    skipped = re.findall(r'^skipped (.+)$', output, re.M)
    require(all(item.endswith('._unsafe_rec') for item in skipped), f'unexpected skips: {skipped}')
    repetitions = re.findall(r'^repeated (.+)$', output, re.M)
    copies = re.findall(r'^copy (\S+) (\S+) (\S+)$', output, re.M)
    require(all((m, alias) in checked for m, _, alias in copies), 'missing project copy')
    return dict(base='Mathlib', replayed=verified, excluded=skipped, repeated=repetitions,
                checked_copies=copies)


def check_sources(root, project, env):
    pin = json.loads((ROOT / 'formal/upstream.json').read_text())
    version = run(['lean', '--version'], project, env, True).strip()
    require('version 4.32.0,' in version and '8c9756b28d64dab099da31a4c09229a9e6a2ef35' in version, version)
    require((project / 'lean-toolchain').read_text().strip() == pin['lean'], 'wrong toolchain')
    require(score.formal_digest() == json.loads((ROOT / 'formal/receipt.json').read_text())['source'],
            'stale parent receipt')
    diff = receipt.same_tree(root)
    require(not diff, f'assembled source mismatch: {diff[:5]}')
    packages = json.loads((project / 'lake-manifest.json').read_text())['packages']
    deps = {pkg['name']: pkg['rev'] for pkg in packages}
    require(deps.get('mathlib') == pin['mathlib'], 'Mathlib drift')
    for name, rev in deps.items():
        path = project / '.lake/packages' / name
        require(run(['git', 'rev-parse', 'HEAD'], path, env, True).strip() == rev, name)
        require(not run(['git', 'status', '--porcelain', '-uno'], path, env, True), name)
    return dict(lean=version, upstream=pin['commit'], dependencies=deps,
                formal_digest=score.formal_digest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path, help='directory prepared by formal/setup.sh')
    extra = parser.add_mutually_exclusive_group()
    extra.add_argument('--closure', type=Path, help='wardReplay executable built by build_checker.sh')
    extra.add_argument('--checker', type=Path, help='lean4lean executable built by build_checker.sh')
    parser.add_argument('--all-steps', action='store_true', help='include all eight pinned step modules')
    parser.add_argument('--report', type=Path, help='new JSON output path')
    parser.add_argument('--objects', type=Path, help='development only: trust a local build of the parent imports')
    args = parser.parse_args()
    root = args.work.resolve()
    project = root / 'project'
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '1'))
    for name in ('LEAN_PATH', 'LEAN_SRC_PATH'):
        env.pop(name, None)
    if (root / 'elan/bin/lean').exists():
        env.update(ELAN_HOME=str(root / 'elan'), PATH=str(root / 'elan/bin') + os.pathsep + env['PATH'])
    run([sys.executable, '-I', '-B', HERE / 'test_audit.py'], ROOT, env)
    run([sys.executable, '-I', '-B', HERE / 'check_spinors.py'], ROOT, env)
    info = check_sources(root, project, env)
    steps = ['01','02','03','04','06','07','11','24'] if args.all_steps else ['01','02','03','24']
    names = {f'Paper.Step{s}': [f'Paper.step{s}'] for s in steps}
    if args.all_steps:
        table = json.loads((ROOT / 'formal/receipt.json').read_text())['theorems']
        require({ts[0] for ts in names.values()} == set(table), 'parent step coverage changed')
    tests = re.findall(r'^(?:lemma|theorem) (test_\w+)\b',
                       (project / 'Paper/TargetTests.lean').read_text(), re.M)
    require(len(set(tests)) == 15, 'expected the 15 pinned target tests')
    names['Paper.TargetTests'] = ['Paper.' + t for t in tests]
    info['parent_imports'] = 'prebuilt' if args.objects else 'lake build'
    if not args.objects:
        run(['lake', 'build', *names], project, env)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        path = run(['lake', 'env', 'printenv', 'LEAN_PATH'], project, env, True).strip()
        env['LEAN_PATH'] = os.pathsep.join([tmp] + ([str(args.objects.resolve())] if args.objects else []) + [path])
        for mod, (ns, public) in MODULES.items():
            names[mod] = [f'Paper.{ns}.{n}' for n in public.split()]
            print(f'Compiling {mod}', flush=True)
            run(['lean', '--trust=0', '-DautoImplicit=false', '-o', Path(tmp) / (mod+'.olean'),
                 mod+'.lean'], HERE, env)
        targets = [t for ts in names.values() for t in ts]
        audit_file = Path(tmp) / 'Audit.lean'
        audit_file.write_text(''.join(f'import {m}\n' for m in names) +
                              ''.join(f'#print axioms {t}\n' for t in targets))
        text = run(['lean', '--trust=0', 'Audit.lean'], tmp, env, True)
        info['axioms'] = audit(text, targets)
        print(f'Checked axiom dependencies of {len(targets)} theorems', flush=True)
        info['second_check'] = {}
        if args.closure:
            info['second_check'] = closure(args.closure.resolve(), names, project, env)
        elif args.checker:
            for mod, ts in names.items():
                info['second_check'][mod] = replay(args.checker.resolve(), mod, ts, project, env)
        else:
            print('Lean4Lean skipped')
    info['supplement'] = {f.name: hashlib.sha256(f.read_bytes()).hexdigest()
                           for f in sorted(HERE.iterdir()) if f.suffix in ('.py', '.lean', '.sh')}
    if args.report:
        with args.report.open('x') as f:
            json.dump(info, f, indent=2, sort_keys=True)
            f.write('\n')
    print('PASS for the listed checks. See README for the trust boundary.')


if __name__ == '__main__':
    main()
