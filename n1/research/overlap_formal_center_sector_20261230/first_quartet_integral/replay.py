"""Offline check of exact source pins, kernel proofs and symbolic fixtures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy
import zipfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'pins.json').read_text())
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def run(*args, cwd=HERE, env=None):
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=env)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout)
        result.check_returncode()
    return result.stdout


def git(root, *args):
    return run('git', *args, cwd=root).decode().strip()


def verify(root, name):
    pin = PINS['git'][name]
    commit = pin['commit']
    assert git(root, 'rev-parse', commit+'^{tree}') == pin['tree']
    for path, blob in pin['blobs'].items():
        assert git(root, 'rev-parse', commit+':'+path) == blob, path
    print(name, commit, pin['tree'], len(pin['blobs']), 'blobs')


def history(root):
    for name in ['main', '907-input', '914-primary', '914-ready', '936-merge']:
        verify(root, name)
    src = PINS['git']
    main = src['main']
    path = 'n1/research/overlap_d11_nonexact_center_flux_20261226/pins.json'
    old = json.loads(git(root, 'show', main['commit']+':'+path))
    assert old['inputs'] == src['907-input']['blobs']
    assert old['commit'] == src['907-input']['commit']
    assert old['donor']['commit'] == src['donor']['commit']
    for path, blob in old['donor']['blobs'].items():
        assert src['donor']['blobs'][path] == blob
    for name in ['914-primary', '914-ready', '936-merge']:
        for path, blob in src[name]['blobs'].items():
            assert main['blobs'][path] == blob
    print('D11 historical input, unchanged #914/#936 blobs and donor pins match')


def proof():
    rev = run('lean','--githash').decode().strip()
    version = {v:k for k,v in PINS['tools'].items()}[rev]
    print(run('lean','--version').decode().strip(), rev)
    decls, reports, used = set(), set(), set()
    audit = b''
    with TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for name in ['Maximal','Orbit','Audit']:
            src = name+'.lean'
            text = (HERE/src).read_text()
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', text)
            ns, = re.findall(r'^namespace (\w+)',text,re.M)
            for d in re.findall(r'^(?:theorem|def|abbrev|inductive|structure) (\w+)',text,re.M):
                decls.add(ns+'.'+d)
            if name == 'Audit':
                audit = run('lean',src,env=env)
                print('lean',src,'OK')
            else:
                output = run('lean','-o',Path(temp)/(name+'.olean'),src,env=env)
                assert not output, output
                print('lean -o <temp>/'+name+'.olean',src,'OK')
    for line in audit.decode().splitlines():
        m = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",line)
        assert m and m[1] not in reports, line
        reports.add(m[1])
        if m[2]:
            used.update(m[2].split(', '))
    assert used <= ALLOWED and reports == decls, (used, reports ^ decls)
    target = 'axioms.txt'
    assert audit == (HERE/target).read_bytes()
    print(len(reports),'public declarations',sorted(used),'byte match',target)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    for name in ['repository','first','second','pressure','pressure-zip','port','donor']:
        parser.add_argument('--'+name,type=Path)
    args = parser.parse_args()
    print('Python', platform.python_version(), 'SymPy', sympy.__version__)
    if args.repository:
        history(args.repository.resolve())
    for root, label in [(args.first,'first'), (args.second,'second'),
                        (args.pressure,'pressure'),(args.port,'1639'), (args.donor,'donor')]:
        if root:
            verify(root.resolve(),label)
    if args.pressure_zip:
        p = PINS['pressure_input']
        a = args.pressure_zip
        assert hashlib.sha256(a.read_bytes()).hexdigest() == p['sha256']
        with zipfile.ZipFile(a) as archive:
            assert not archive.testzip()
            d = json.loads(archive.read('revision.json'))
            q = PINS['git']['pressure']
            assert (d['commit'],d['tree'],d['git_blobs']) == (q['commit'],q['tree'],q['blobs'])
            assert d['base'] == PINS['git']['main']['commit']
            assert d['path'] == p['path'] and d['lane_tree'] == p['lane_tree']
            for name, blob in q['blobs'].items():
                data = archive.read(name)
                assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == blob
            b, = [n for n in archive.namelist() if n.endswith('.bundle')]
            assert hashlib.sha256(archive.read(b)).hexdigest() == d['bundle_sha256'] == p['bundle_sha256']
            print('Pressure ZIP and bundle',p['sha256'],p['bundle_sha256'],len(q['blobs']),'blobs')
    proof()
    for name in ['check_opening.py','check_block.py','check_signed.py','check_twist.py']:
        print('python3 -I -B', name)
        print(run(sys.executable,'-I','-B',name).decode().strip())
    print('Finite replay complete')


if __name__ == '__main__':
    main()
