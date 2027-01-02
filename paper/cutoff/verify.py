#!/usr/bin/env python3
"""Check the cutoff comparison in the pinned project. See README.md."""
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
WARD = HERE.parent / 'ward'
sys.path.insert(0, str(WARD))
from replay import AXIOMS, audit, check_sources, closure, require, run, score

MODULES = ('Fiber Excursion Stars Exclusion Sources Action Pressure Comparison Sparse '
           'Seams Planes Frame Pairing Oriented Flow Integral Startup '
           'Derivative Exterior Transition Charge Ordered '
           'Wick Contacts '
           'Native '
           'Separated Region FieldNorm '
           'Pairs Physical').split()


def digest():
    files = [*sorted((HERE / 'Cutoff').glob('*.lean')), HERE / 'verify.py',
             HERE / 'closure.patch', HERE / 'build_checker.sh',
             WARD / 'replay.py', WARD / 'ReplayClosure.lean', WARD / 'build_checker.sh']
    return {str(p.relative_to(HERE.parent)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in files}


def declarations():
    require({p.stem for p in (HERE / 'Cutoff').glob('*.lean')} == set(MODULES),
            'unexpected set of Lean files')
    names = {}
    parents = set()
    for mod in MODULES:
        source = (HERE / 'Cutoff' / (mod + '.lean')).read_text()
        for imp in re.findall(r'^import (\S+)$', source, re.M):
            if imp.startswith('Cutoff.'):
                require(imp in names, f'{mod}: import out of order {imp}')
            else:
                require(imp.startswith(('Paper.', 'YM.')), f'unexpected parent {imp}')
                parents.add(imp)
        items = re.findall(r'^(?:lemma|theorem) ([\w\']+)(?=\s)', source, re.M)
        require(items and len(items) == len(re.findall(r'^\s*(?:lemma|theorem)\b', source, re.M)),
                f'check theorem list for {mod}')
        spaces = set(re.findall(r'^namespace (\S+)$', source, re.M))
        require(len(spaces) == 1 and spaces <= {'Paper.FermionFiber', 'Paper.CutComparison'},
                f'unexpected namespaces for {mod}')
        names['Cutoff.' + mod] = [
            next(iter(spaces)) + '.' + n for n in items]
    targets = [n for group in names.values() for n in group]
    require(len(set(targets)) == len(targets), 'repeated theorem')
    require(parents and {'Paper.Step03', 'Paper.Step24'} <= parents, 'missing parent')
    return names, targets, sorted(parents)


def compare_report(report, names, targets, parents, sources):
    """Check local coverage and provenance only. This does not run Lean."""
    root = HERE.parents[1]
    pin = json.loads((root / 'formal/upstream.json').read_text())
    require(report['sources'] == sources, 'supplement source mismatch')
    require(report['formal_digest'] == score.formal_digest(), 'formal source mismatch')
    require(report['upstream'] == pin['commit'] and
            report['dependencies']['mathlib'] == pin['mathlib'], 'wrong pins')
    require(report['parents'] == parents and report['parent_imports'] == 'lake build',
            'wrong parent imports')
    require(set(report['axioms']) == set(targets), 'theorem coverage mismatch')
    require(all(set(xs) <= AXIOMS for xs in report['axioms'].values()), 'extra axiom')
    require(report['rejected'] == 'project axiom: CutoffControl CutoffControl.injected',
            'missing negative control')
    require(report['conflict'] == 'conflicting constant: CutoffOther CutoffFirst.shared',
            'missing conflict control')
    check = report['second_check']
    require(not check['repeated'], 'duplicate proof left unchecked')
    copies = check['checked_copies']
    require(any(n == 'YM.Boundary.Small.trainB.eq_def' for _, n, _ in copies),
            'missing second equation proof')
    require(len({c for _, _, c in copies}) == len(copies) and all(
        c == f'CutoffReplay.{m}.{n}' for m, n, c in copies), 'incorrect replay aliases')
    require(check['base'] == 'Mathlib', 'wrong replay base')
    replayed = check['replayed']
    require(set(parents) | set(names) <= set(replayed), 'incomplete replay')
    require(all(replayed[m] >= len(ts) for m, ts in names.items()), 'short replay')
    require(all(x.endswith('._unsafe_rec') for x in check['excluded']), 'unexpected skip')
    print(f"Source match for {len(names)} modules and {len(targets)} named proofs. "
          "No compiler or checker was run by this comparison.")


def negative(checker, project, work, env):
    """Require a project axiom to fail for the stated reason, before the positive run."""
    src = work / 'CutoffControl.lean'
    src.write_text('axiom CutoffControl.injected : False\n'
                   'theorem CutoffControl.bad : False := CutoffControl.injected\n')
    run(['lean', '--trust=0', '-o', 'CutoffControl.olean', src.name], work, env)
    out = subprocess.run([checker, 'CutoffControl'], cwd=project, env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    msg = 'project axiom: CutoffControl CutoffControl.injected'
    require(out.returncode and msg in out.stdout, f'negative control failed: {out.stdout[-500:]}')
    print('Rejected ' + msg, flush=True)
    (work / 'CutoffControl.olean').unlink()
    src.unlink()
    return msg


def conflict(checker, project, work, env):
    """Sharing a name never permits a different statement."""
    for name, proposition in [('CutoffFirst', 'True'), ('CutoffOther', 'True ∧ True')]:
        src = work / (name + '.lean')
        src.write_text(f'theorem CutoffFirst.shared : {proposition} := by simp\n')
        run(['lean', '--trust=0', '-o', name + '.olean', src.name], work, env)
    out = subprocess.run([checker, 'CutoffFirst', 'CutoffOther'], cwd=project, env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    msg = 'conflicting constant: CutoffOther CutoffFirst.shared'
    require(out.returncode and msg in out.stdout, f'conflict control failed: {out.stdout[-500:]}')
    print('Rejected ' + msg, flush=True)
    return msg


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', nargs='?', type=Path, help='work directory from formal/setup.sh')
    parser.add_argument('--sources-only', action='store_true',
                        help='compare the stored receipt to these sources without running Lean')
    parser.add_argument('--closure', type=Path, help='cutoffReplay executable from paper/cutoff/build_checker.sh')
    parser.add_argument('--report', type=Path, help='new JSON file')
    args = parser.parse_args()
    names, targets, parents = declarations()
    sources = digest()
    if args.sources_only:
        if args.work or args.closure or args.report:
            parser.error('--sources-only takes no other arguments')
        compare_report(json.loads((HERE / 'verified.json').read_text()),
                       names, targets, parents, sources)
        return
    if not args.work or (args.report and not args.closure):
        parser.error('supply the work directory and use --closure for a report')
    root = args.work.resolve()
    project = root / 'project'
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '1'))
    for var in ['LEAN_PATH', 'LEAN_SRC_PATH']:
        env.pop(var, None)
    if (root / 'elan/bin/lean').exists():
        env.update(ELAN_HOME=str(root / 'elan'), PATH=str(root / 'elan/bin') + os.pathsep + env['PATH'])
    info = check_sources(root, project, env)
    info.update(sources=sources, parents=parents, parent_imports='lake build')
    run(['lake', 'build', *parents], project, env)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        work = Path(tmp)
        (work / 'Cutoff').mkdir()
        path = run(['lake', 'env', 'printenv', 'LEAN_PATH'], project, env, True).strip()
        env['LEAN_PATH'] = os.pathsep.join([tmp, path])
        for m in names:
            f = Path(*m.split('.')).with_suffix('.lean')
            print(f'Compiling {m} ({len(names[m])} named proofs)', flush=True)
            run(['lean', '--trust=0', '-DautoImplicit=false', '-DwarningAsError=true',
                 '-o', work / f.with_suffix('.olean'), f], HERE, env)
        src = work / 'Audit.lean'
        src.write_text(''.join(f'import {m}\n' for m in names) +
                       ''.join(f'#print axioms {n}\n' for n in targets))
        info['axioms'] = audit(run(['lean', '--trust=0', src.name], work, env, True), targets)
        print(f'Audited {len(targets)} named proofs', flush=True)
        if args.closure:
            checker = args.closure.resolve()
            info['checker_sha256'] = hashlib.sha256(checker.read_bytes()).hexdigest()
            info['rejected'] = negative(checker, project, work, env)
            info['conflict'] = conflict(checker, project, work, env)
            info['second_check'] = closure(checker, names, project, env)
        else:
            print('Lean4Lean skipped')
    require(sources == digest(), 'supplement changed during the check')
    if args.report:
        compare_report(info, names, targets, parents, sources)
        with args.report.open('x') as f:
            json.dump(info, f, indent=2, sort_keys=True)
            f.write('\n')
    print('Checks passed within the scope recorded above.')


if __name__ == '__main__':
    main()
