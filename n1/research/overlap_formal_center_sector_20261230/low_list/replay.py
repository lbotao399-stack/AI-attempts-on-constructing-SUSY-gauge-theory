"""Replay the standalone finite proofs and the exact tests. No network access."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy

ROOT = Path(__file__).resolve().parent
PINS = json.loads((ROOT/'pins.json').read_text())
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def run(*args, cwd=ROOT, env=None):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        p.check_returncode()
    return p.stdout


def git(root, *args):
    return run('git', *args, cwd=root).decode().strip()


def verify_pin(root, name):
    pin = PINS['git'][name]
    commit = pin['commit']
    assert git(root, 'rev-parse', commit+'^{tree}') == pin['tree']
    for path, blob in pin['blobs'].items():
        assert git(root, 'rev-parse', commit+':'+path) == blob, path
    print(name, commit, pin['tree'], len(pin['blobs']), 'blobs')


def source_history(root):
    for name in ['main', '907-input', '914-primary', '914-ready', '936-merge']:
        verify_pin(root, name)
    pins = PINS['git']
    main = pins['main']
    folder = 'n1/research/overlap_d11_nonexact_center_flux_20261226/'
    old = json.loads(git(root, 'show', main['commit']+':'+folder+'pins.json'))
    assert old['inputs'] == pins['907-input']['blobs']
    assert old['commit'] == pins['907-input']['commit']
    assert old['donor']['commit'] == pins['donor']['commit']
    for path, blob in old['donor']['blobs'].items():
        assert pins['donor']['blobs'][path] == blob
    for name in ['914-primary', '914-ready', '936-merge']:
        for path, blob in pins[name]['blobs'].items():
            assert main['blobs'][path] == blob
    print('D11 historical input, unchanged #914/#936 blobs and donor pins match')


def proof():
    rev = run('lean','--githash').decode().strip()
    versions = {v:k for k,v in PINS['tools'].items()}
    version = versions[rev]
    print(run('lean','--version').decode().strip(),rev)
    with TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        decls, reports, used = set(), set(), set()
        audit = b''
        for name in ['Clip', 'Powers', 'Square', 'Bridge', 'Audit']:
            src = name+'.lean'
            text = (ROOT/src).read_text()
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', text)
            decls.update(re.findall(r'^(?:theorem|def|abbrev|inductive|structure) (\w+)',text,re.M))
            if name == 'Audit':
                audit = run('lean',src,env=env)
            else:
                output = run('lean','-o',Path(temp)/(name+'.olean'),src,env=env)
                assert not output, output
                print('lean -o <temp>/'+name+'.olean',src,'OK')
        for line in audit.decode().splitlines():
            m = re.fullmatch(r"'LowList\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",line)
            assert m and m[1] not in reports, line
            reports.add(m[1])
            if m[2]:
                used.update(m[2].split(', '))
        assert used <= ALLOWED and reports == decls
        target = 'axioms419.txt' if version == '4.19.0' else 'axioms432.txt'
        assert audit == (ROOT/target).read_bytes()
        print('lean Audit.lean',len(decls),'declarations',sorted(used),'byte match',target)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    for name in ['repository','first','port','donor']:
        parser.add_argument('--'+name,type=Path)
    args = parser.parse_args()
    print('Python', platform.python_version(), 'SymPy', sympy.__version__)
    if args.repository:
        source_history(args.repository.resolve())
    for root, label in [(args.first,'first'), (args.port,'1639'), (args.donor,'donor')]:
        if root:
            verify_pin(root.resolve(),label)
    proof()
    for name in ['check_scalar.py','challenge.py','private.py','check_rows.py','complex_rows.py']:
        print('python3 -I -B', name)
        print(run(sys.executable,'-I','-B',name).decode().strip())
    print('Finite replay complete')


if __name__ == '__main__':
    main()
