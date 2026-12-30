"""Rebuild the even-sector Lean modules with the objects produced by prepare.py."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE/'pins.json').read_text())
CUBE = '8b7ecb0adc74d46cc836721b364090b02debab2e607c3b4d2803dc7adc10cc3c'
STAGES = [
    [['QSeam', 'SheetPeriods'], ['Intertwine', 'MixedFourier', 'WaveSlots', 'ColorKernel']],
    [['ChangeFaces', 'TorusBridge', 'PeriodChange'],
     ['EvenAnchor', 'SeamChoice', 'Resonance', 'Reduction', 'CutLabels', 'CutSpin', 'CutPath']],
    [['ExternalEven']],
]
FINAL = ['SmallRank', 'ParityNear', 'LiftTest']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, cwd, env):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    check(p.returncode == 0, p.stdout)
    return p.stdout


def audit(code, out, cube=False):
    names = re.findall(r'^#print axioms (\S+)', code, re.M)
    if not cube:
        decls = re.findall(r'^(?:private )?(?:theorem|lemma) (\w+)', code, re.M)
        decls += re.findall(r'^def (kernel_equiv) ', code, re.M)
        check(sorted(names) == sorted(decls) and len(set(names)) == len(names), names)
    check(len(names) == len(out.splitlines()), out)
    for name, line in zip(names, out.splitlines()):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        check(m and m[1].split('.')[-1] == name.split('.')[-1], line)
        check(set(m[2].split(', ')) <= ALLOWED, line)
    return len(names)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('deps', type=Path)
    p.add_argument('obj', type=Path)
    p.add_argument('cubical', type=Path)
    p.add_argument('--final', action='store_true')
    args = p.parse_args()
    deps, obj = args.deps.resolve(), args.obj.resolve()
    data = json.loads((deps/'build.json').read_text())
    check(data['pins'] == sha(HERE/'pins.json'), 'wrong input pins')
    check({f.name: sha(f) for f in deps.glob('*.olean')} == data['objects'], 'supplier objects')
    check(len(data['objects']) == 49, 'supplier inventory')
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(
        [str(obj), str(deps)] + data['paths']))
    check(run(['lean', '--version'], HERE, env).strip() == PIN['lean'], 'Lean version')
    lean = ['lean', '-j1', '-DwarningAsError=true']
    check(sha(args.cubical) == CUBE, 'Cubical SHA256')
    core = [name for stage in STAGES for group in stage for name in group]

    def compile_group(names):
        results = []
        for name in names:
            f = HERE/(name+'.lean')
            raw = f.read_text()
            check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', raw), name)
            out = run(lean + ['-o', str(obj/(name+'.olean')), f.name], HERE, env)
            check(f.read_text() == raw, 'changed during compilation')
            results.append((name, sha(f), audit(raw, out), out))
        return results

    def receipt():
        return dict(dependencies=sha(deps/'build.json'),
                    sources={k: sha(HERE/(k+'.lean')) for k in core},
                    objects={k: sha(obj/(k+'.olean')) for k in core+['Cubical']})

    if not args.final:
        obj.mkdir(exist_ok=False)
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'Cubical.lean'
            f.write_bytes(args.cubical.read_bytes())
            out = run(lean + ['-Dlinter.unusedSimpArgs=false', '-o',
                              str(obj/'Cubical.olean'), f.name], tmp, env)
            print('Cubical', CUBE, audit(f.read_text(), out, cube=True))
            print(out, end='')
        stages = STAGES
    else:
        check(receipt() == json.loads((obj/'receipt.json').read_text()), 'core receipt')
        check(set(core + FINAL) == {p.stem for p in HERE.glob('*.lean')}, 'inventory')
        stages = [[[k] for k in FINAL[:-1]], [[FINAL[-1]]]]
    count = modules = 0
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        for stage in stages:
            for group in pool.map(compile_group, stage):
                for mod, digest, n, log in group:
                    print(mod, digest, 'audits', n)
                    print(log, end='')
                    count += n
                    modules += 1
    print('PASS', modules, 'modules', count, 'audits')
    if args.final:
        print(run([sys.executable, '-I', '-B', 'check.py'], HERE, env), end='')
        print(run([sys.executable, '-I', '-B', 'jet.py'], HERE, env), end='')
        print('PASS exact symbolic checks')
    else:
        (obj/'receipt.json').write_text(json.dumps(receipt(), sort_keys=True, indent=2)+'\n')


if __name__ == '__main__':
    main()
