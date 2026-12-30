"""Offline lane replay. Optional flags add immutable source/dependency checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import argparse
import hashlib
import json
import platform
import re
import subprocess
import sys
import sympy

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE/'pins.json').read_bytes())
VERSIONS = {
    '6caaee842e9495688c1567e78c0e68dbb96942aa': '4.19.0',
    '8c9756b28d64dab099da31a4c09229a9e6a2ef35': '4.32.0',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*cmd, cwd=HERE, env=None):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, cwd=cwd, env=env)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        p.check_returncode()
    return p.stdout


def git(root, *args):
    return run('git', *args, cwd=root).decode().strip()


def pin(root, key):
    meta = PINS['git'][key]
    ref = meta['commit']
    assert git(root, 'rev-parse', ref+'^{tree}') == meta['tree']
    for name, sha in meta['blobs'].items():
        assert git(root, 'rev-parse', f'{ref}:{name}') == sha, name
    print(key, ref, meta['tree'], len(meta['blobs']), 'blobs')


def history(root):
    for key in ['main', '907-input', '914-primary', '914-ready', '936-merge']:
        pin(root, key)
    ref = PINS['git']['main']['commit']
    parent = 'n1/research/overlap_d11_nonexact_center_flux_20261226/'
    old = json.loads(run('git','show', f'{ref}:{parent}pins.json',cwd=root))
    assert old['inputs'] == PINS['git']['907-input']['blobs']
    assert old['commit'] == PINS['git']['907-input']['commit']
    assert old['donor']['commit'] == PINS['git']['donor']['commit']
    for name, sha in old['donor']['blobs'].items():
        assert PINS['git']['donor']['blobs'][name] == sha
    for key in ['914-primary','914-ready','936-merge']:
        for name, sha in PINS['git'][key]['blobs'].items():
            assert PINS['git']['main']['blobs'][name] == sha
    print('historical D11 pins and donor references match')


def project(root):
    pinned = json.loads((HERE/'deps.json').read_bytes())
    header = json.loads((HERE/'source_deps.json').read_bytes())
    for f, sha in {**PINS['assembled_sha256'], **pinned['root_sha256']}.items():
        assert hashlib.sha256((root/f).read_bytes()).hexdigest() == sha
    pkgs = json.loads((root/'lake-manifest.json').read_bytes())['packages']
    assert [i['rev'] for i in pkgs] == [i['rev'] for i in pinned['packages']]
    for p in pinned['packages']:
        repo = root/'.lake/packages'/p['name']
        assert git(repo,'rev-parse','HEAD') == p['rev']
        assert git(repo,'rev-parse','HEAD^{tree}') == p['tree']
        assert not git(repo,'diff','--name-status','HEAD')
    env = dict(os.environ, LEAN_SRC_PATH=os.pathsep.join(['.', '.lake/packages/mathlib']))
    for path, meta in header['modules'].items():
        assert hashlib.sha256((root/path).read_bytes()).hexdigest() == meta['sha256']
        deps = set()
        for line in run('lean','--src-deps',path,cwd=root,env=env).decode().splitlines():
            f = Path(line)
            assert (root/f).is_file()
            if f.is_absolute():
                assert f.name == 'Init.lean'
            else:
                deps.add(str(f))
        assert sorted(deps) == meta['imports_excl_Init']
    print('assembled bytes and header scan only', len(header['modules']), 'modules,',
          len(header['mathlib_direct']), 'Mathlib roots,', len(pkgs), 'dependency trees')


def core(version):
    mods = ['Majorana','Ordered','Spectral','Lift','Laplace']
    with TemporaryDirectory() as dest:
        env = dict(os.environ, LEAN_PATH=dest)
        expected = set()
        for name in mods:
            src = name+'.lean'
            out = run('lean','-o',Path(dest)/(name+'.olean'),src,env=env)
            assert not out, out
            text = (HERE/src).read_text()
            assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text)
            expected.update(re.findall(r'^(?:theorem|def|abbrev|inductive|structure) (\w+)', text, re.M))
            print('lean -o <temp>/'+name+'.olean',src,'OK')
        audit = run('lean','Audit.lean',env=env)
        used = set()
        names = set()
        for line in audit.decode().splitlines():
            match = re.fullmatch(r"'Majorana1655\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",line)
            assert match, line
            names.add(match[1])
            if match[2]:
                used.update(match[2].split(', '))
        assert used <= ALLOWED and names == expected
        target = 'axioms.txt' if version == '4.19.0' else 'axioms432.txt'
        assert audit == (HERE/target).read_bytes(), target
        print('lean Audit.lean',len(names),'declarations',sorted(used),'byte match',target)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser()
    for flag in ['repository', 'port', 'donor', 'project']:
        parser.add_argument('--'+flag,type=Path)
    args = parser.parse_args()
    rev = run('lean','--githash').decode().strip()
    version = VERSIONS[rev]
    print('Python',platform.python_version(),'SymPy',sympy.__version__)
    print(run('lean','--version').decode().strip(),rev)
    if args.repository:
        history(args.repository.resolve())
    if args.port:
        pin(args.port.resolve(),'1639')
    if args.donor:
        pin(args.donor.resolve(),'donor')
    if args.project:
        assert version == '4.32.0'
        project(args.project.resolve())
    core(version)
    for name in ['source','degree']:
        program = 'check_'+name+'.py'
        data = run(sys.executable,'-I','-B',program)
        assert data == (HERE/(name+'.json')).read_bytes()
        print('python3 -I -B',program,'byte match',hashlib.sha256(data).hexdigest())
    print('PASS')


if __name__ == '__main__':
    main()
