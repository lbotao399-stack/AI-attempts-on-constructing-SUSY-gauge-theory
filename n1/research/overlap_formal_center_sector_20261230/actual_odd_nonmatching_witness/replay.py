"""Rebuild the actual nonmatching proof on the uniform dependency graph."""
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
    expected = re.findall(r'^(?:private )?(?:theorem|lemma) ([\w.]+)', raw, re.M)
    names = re.findall(r'^#print axioms (\S+)', raw, re.M)
    check(sorted(names) == sorted(expected) and len(set(names)) == len(names), names)
    check(len(names) == len(out.splitlines()), out)
    for name, line in zip(names, out.splitlines()):
        m = re.fullmatch(r"'Actual1655.EvenFlux\.([^']+)' depends on axioms: \[(.*)\]", line)
        check(m and m[1] == name, line)
        check(set(m[2].split(', ')) <= ALLOWED, line)
    return len(names)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ('even_zip', 'deps', 'base', 'out', 'odd_zip', 'odd', 'minimal_zip', 'minimal', 'uniform_zip', 'uniform'):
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

    uniform = a.uniform.resolve()
    check(sha(a.uniform_zip.read_bytes()) == PIN['uniform_sha256'], 'wrong uniform ZIP')
    with zipfile.ZipFile(a.uniform_zip) as z:
        meta = json.loads(z.read('RECEIPT.json'))
        check(all(meta[k] == v for k, v in PIN['uniform'].items()), 'wrong uniform receipt')
        prefix = meta['path']+'/'
        check(sha(z.read(prefix+'kernel.txt')) == PIN['uniform_kernel'], 'wrong uniform kernel log')
        prev = z.read(prefix+'pins.json')
        check(sha(prev) == PIN['uniform_pins'], 'wrong uniform pins')
        check(all(PIN[k] == v for k, v in json.loads(prev).items()), 'uniform pin mismatch')
        check(sha(z.read(prefix+'replay.txt')) == PIN['uniform_log'], 'wrong uniform log')
        check(all(sha(z.read(k)) == v['sha256'] for k, v in meta['files'].items()),
              'uniform file mismatch')
    check({x.stem: sha(x.read_bytes()) for x in uniform.glob('*.olean')}
          == PIN['uniform_build'] and len(PIN['uniform_build']) == 33, 'uniform objects')
    print('PASS pinned uniform ZIP, 33 uniform objects')

    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(
        [str(out), str(uniform), str(minimal), str(odd), str(base), str(deps)] + data['paths']))
    version = run(['lean', '--version'], env).strip()
    check(version == PIN['lean'], 'Lean version')
    print(version)
    raw = {f.stem: f.read_text() for f in sorted(HERE.glob('*.lean'))}
    imports = {m: set(re.findall(r'^import (\S+)', s, re.M)) for m, s in raw.items()}
    check(set.union(*imports.values()) - set(raw) == {'MatchingGap','PhysicalSeed'}, 'imports')
    visited = set()

    def visit(m):
        if m in visited or m not in raw:
            return
        visited.add(m)
        for i in imports[m]:
            visit(i)

    visit('OddGap')
    check(visited == set(raw), 'unlinked source '+str(set(raw)-visited))
    check(len(raw) == 56, 'inventory')
    out.mkdir(exist_ok=False)
    lean = ['lean', '-j1', '-DwarningAsError=true']
    print(' '.join(lean))

    def compile_one(name):
        f = HERE/(name+'.lean')
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', raw[name]), name)
        obj = out/(name+'.olean')
        output = run(lean + ['-o', str(obj), f.name], env)
        check(f.read_text() == raw[name], 'changed during compilation')
        return sha(f.read_bytes()), sha(obj.read_bytes()), audit(raw[name], output), output

    # Stable log order regardless of the order in which workers complete.
    remaining = set(raw)
    records = {}
    submitted = {}
    from concurrent.futures import wait, FIRST_COMPLETED
    with ThreadPoolExecutor(max_workers=3) as pool:
        while remaining or submitted:
            ready = sorted(m for m in remaining if imports[m].intersection(raw) <= records.keys())
            for m in ready[:3-len(submitted)]:
                submitted[pool.submit(compile_one,m)] = m
                remaining.remove(m)
            check(submitted, 'dependency cycle')
            for task in wait(submitted,return_when=FIRST_COMPLETED).done:
                m = submitted.pop(task)
                records[m] = task.result()
    count = 0
    for m in sorted(records):
        source, obj, total, output = records[m]
        print(m,source,obj,total)
        print(output,end='')
        count += total
    check(count == 199, 'audit total')
    print('PASS',len(records),'modules',count,'audits')
    for f in ['check_permutations','check_estimates','check_winding']:
        print(f, sha((HERE/(f+'.py')).read_bytes()))
        print(run([sys.executable, '-I', '-B', f+'.py'], env), end='')
    print('PASS exact symbolic checks')


if __name__ == '__main__':
    main()
