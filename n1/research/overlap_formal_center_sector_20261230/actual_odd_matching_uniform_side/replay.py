"""Rebuild the actual uniform matching proof on the exact side-20 dependency graph."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE/'pins.json').read_text())
STAGES = [
    [['UniformConstants','AngleRoot','ScaleTests','UniformForm','UniformMove','MatchingSquare'],
     ['HarperBounds','HarperForm','HarperClock','UniformTrial','UniformGround','ClockUpper']],
    [['ScaleSpin','ScaleTransfer','ScaleGrading','AngleShift','AnglePhase','UniformOffset'],
     ['KineticPair','KineticBound','PlaneAssembly','JointClock','DoubleClock','DoubleLap']],
    [['SiteWeyl','PeriodPower','ScaleInputs'],
     ['SpectralCut','UniformHarper','UniformClient']],
    [['PhysicalSeed','UniformMatching','MatchingGap']],
]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(argv, env):
    p = subprocess.run(argv, cwd=HERE, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    check(p.returncode == 0, p.stdout)
    return p.stdout


def audit(raw, out):
    expected = re.findall(r'^(?:private )?(?:theorem|lemma) (\w+)', raw, re.M)
    names = re.findall(r'^#print axioms (\S+)', raw, re.M)
    check(sorted(names) == sorted(expected) and len(set(names)) == len(names), names)
    check(len(names) == len(out.splitlines()), out)
    for name, line in zip(names, out.splitlines()):
        m = re.fullmatch(r"'Actual1655.EvenFlux\.([^']+)' depends on axioms: \[(.*)\]", line)
        check(m and m[1] == ('Harper.' if 'namespace Actual1655.EvenFlux.Harper' in raw else '') + name, line)
        check(set(m[2].split(', ')) <= ALLOWED, line)
    return len(names)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ('even_zip', 'deps', 'base', 'out', 'odd_zip', 'odd', 'minimal_zip', 'minimal'):
        p.add_argument(field, type=Path)
    a = p.parse_args()
    deps, base, out = a.deps.resolve(), a.base.resolve(), a.out.resolve()
    check(sha(a.even_zip.read_bytes()) == PIN['even_sha256'], 'wrong even ZIP')
    with zipfile.ZipFile(a.even_zip) as z:
        meta = json.loads(z.read('RECEIPT.json'))
        check(all(meta[k] == v for k, v in PIN['even'].items()), 'wrong even receipt')
        prefix = meta['path']+'/'
        old = z.read(prefix+'pins.json')
        check(sha(old) == PIN['even_pins'], 'wrong even pins')
        check(all(PIN[k] == v for k, v in json.loads(old).items()), 'input pin mismatch')
        check(sha(z.read(prefix+'replay.txt')) == PIN['even_log'], 'wrong even log')
        core = json.loads((base/'receipt.json').read_text())
        check(len(core['sources']) == 17 and all(
            sha(z.read(prefix+m+'.lean')) == h for m, h in core['sources'].items()), 'even sources')
    data = json.loads((deps/'build.json').read_text())
    check(core['dependencies'] == sha((deps/'build.json').read_bytes()), 'supplier receipt')
    check(data['pins'] == PIN['even_pins'], 'supplier pins')
    check({x.name: sha(x.read_bytes()) for x in deps.glob('*.olean')}
          == data['objects'] == PIN['supplier_build'], 'supplier objects')
    check({x.stem: sha(x.read_bytes()) for x in base.glob('*.olean')}
          == PIN['even_build'], 'even objects')
    check(len(data['objects']) == 49 and len(PIN['even_build']) == 21, 'inventory')
    print('PASS pinned prior ZIP, 49 supplier, 20 even and 1 cubical objects')

    odd = a.odd.resolve()
    check(sha(a.odd_zip.read_bytes()) == PIN['odd_sha256'], 'wrong Cartan ZIP')
    with zipfile.ZipFile(a.odd_zip) as z:
        meta = json.loads(z.read('RECEIPT.json'))
        check(all(meta[k] == v for k, v in PIN['odd'].items()), 'wrong Cartan receipt')
        prefix = meta['path']+'/'
        prev = z.read(prefix+'pins.json')
        check(sha(prev) == PIN['odd_pins'], 'wrong Cartan pins')
        check(all(PIN[k] == v for k, v in json.loads(prev).items()), 'Cartan pin mismatch')
        check(sha(z.read(prefix+'replay.txt')) == PIN['odd_log'], 'wrong Cartan log')
        check(all(sha(z.read(k)) == v['sha256'] for k, v in meta['files'].items()),
              'Cartan file mismatch')
    check({x.stem: sha(x.read_bytes()) for x in odd.glob('*.olean')}
          == PIN['odd_build'] and len(PIN['odd_build']) == 31, 'Cartan objects')
    print('PASS pinned Cartan ZIP, 30 Cartan and 1 Flux objects')

    minimal = a.minimal.resolve()
    check(sha(a.minimal_zip.read_bytes()) == PIN['minimal_sha256'], 'wrong minimal ZIP')
    with zipfile.ZipFile(a.minimal_zip) as z:
        meta = json.loads(z.read('RECEIPT.json'))
        check(all(meta[k] == v for k, v in PIN['minimal'].items()), 'wrong minimal receipt')
        prefix = meta['path']+'/'
        prev = z.read(prefix+'pins.json')
        check(sha(prev) == PIN['minimal_pins'], 'wrong minimal pins')
        check(all(PIN[k] == v for k, v in json.loads(prev).items()), 'minimal pin mismatch')
        check(sha(z.read(prefix+'replay.txt')) == PIN['minimal_log'], 'wrong minimal log')
        check(all(sha(z.read(k)) == v['sha256'] for k, v in meta['files'].items()),
              'minimal file mismatch')
    check({x.stem: sha(x.read_bytes()) for x in minimal.glob('*.olean')}
          == PIN['minimal_build'] and len(PIN['minimal_build']) == 29, 'minimal objects')
    print('PASS pinned minimal ZIP, 29 minimal objects')

    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(
        [str(out), str(minimal), str(odd), str(base), str(deps)] + data['paths']))
    version = run(['lean', '--version'], env).strip()
    check(version == PIN['lean'], 'Lean version')
    print(version)
    modules = [m for stage in STAGES for group in stage for m in group]
    check(len(set(modules)) == len(modules) == 33, 'plan')
    check(set(modules) == {x.stem for x in HERE.glob('*.lean')}, 'source inventory')
    out.mkdir(exist_ok=False)
    lean = ['lean', '-j1', '-DwarningAsError=true']
    print(' '.join(lean))

    def compile_group(names):
        results = []
        for name in names:
            f = HERE/(name+'.lean')
            raw = f.read_text()
            check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', raw), name)
            output = run(lean + ['-o', str(out/(name+'.olean')), f.name], env)
            check(f.read_text() == raw, 'changed during compilation')
            results.append((name, sha(f.read_bytes()), audit(raw, output), output))
        return results

    count = 0
    with ThreadPoolExecutor(max_workers=2) as pool:
        for stage in STAGES:
            for group in pool.map(compile_group, stage):
                for name, digest, total, report in group:
                    print(name, digest, total)
                    print(report, end='')
                    count += total
    check(count == 168, 'missing audits')
    print('PASS', len(modules), 'modules', count, 'audits')
    for f in ['harper','check_uniform_trial','check_physical']:
        print(f, sha((HERE/(f+'.py')).read_bytes()))
        print(run([sys.executable, '-I', '-B', f+'.py'], env), end='')
    print('PASS exact symbolic checks')


if __name__ == '__main__':
    main()
