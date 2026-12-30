"""Run only the scoped supplier. No network access and no in-tree builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
pins = json.loads((here / 'pins.json').read_text())
modules = ('Cubical', 'Flat', 'Classes', 'Transport', 'Operator')
flux = 'n1/research/overlap_d11_nonexact_center_flux_20261226/Flux.lean'
allowed = {'propext', 'Quot.sound', 'Classical.choice'}


def run(args, **kwargs):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    if p.returncode:
        sys.stderr.write(p.stdout.decode())
        p.check_returncode()
    return p.stdout


def check(data, meta):
    assert hashlib.sha256(data).hexdigest() == meta['sha256']
    blob = b'blob %d\0' % len(data) + data
    assert hashlib.sha1(blob).hexdigest() == meta['git']


def verify(root, name):
    pin = pins[name]
    git = ['git', '-C', root]
    def obj(spec):
        return run(git+['rev-parse', '--verify', spec]).decode().strip()
    assert obj(pin['commit']+'^{tree}') == pin['tree']
    for f, m in pin['blobs'].items():
        assert obj(pin['commit']+':'+f) == m['git']
        check(run(git+['cat-file', 'blob', m['git']]), m)
    print(name, pin['commit'], pin['tree'], len(pin['blobs']), 'verified blobs')


def lean(compiler, file, scratch, audit):
    target = file.stem+'.olean'
    cmd = [compiler, '-o', target, file.name]
    env = dict(os.environ, LEAN_PATH=str(scratch))
    if '4.32.0' in audit:
        cmd.insert(1, '-Dlinter.unusedSimpArgs=false')
    print('$ lean', *cmd[1:])
    data = run(cmd, cwd=scratch, env=env).decode()
    if 'warning:' in data or 'error:' in data or 'sorryAx' in data:
        raise RuntimeError(data)
    if file.stem == 'Audit':
        return data


def declarations(path):
    space = []
    for line in path.read_text().splitlines():
        if line.startswith('namespace '):
            space.append(line.split()[1])
        elif line.startswith('end '):
            assert line.split()[1] == space.pop()
        else:
            m = re.match(r'^(?:@\[simp\] )?theorem (\w+)\b', line)
            if m:
                yield '.'.join(space+[m.group(1)])


def build(compiler, src):
    version = run([compiler, '--version']).decode().strip()
    print(version)
    assert '4.19.0' in version or '4.32.0' in version
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        (scratch/'Flux.lean').write_bytes(src)
        names = ['CenterFlux.massOrder']
        for mod in modules:
            file = here/(mod+'.lean')
            names.extend(declarations(file))
            shutil.copyfile(file, scratch/file.name)
        text = 'import Operator\n' + ''.join(f'#print axioms {i}\n' for i in names)
        (scratch/'Audit.lean').write_text(text)
        for mod in ('Flux',) + modules + ('Audit',):
            result = lean(compiler, scratch/(mod+'.lean'), scratch, version)
        found = {}
        for line in result.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
            assert m, line
            ax = set(m[2].split(', ')) if m[2] else set()
            assert ax <= allowed, line
            found[m[1]] = sorted(ax)
        assert set(names) == set(found)
        for group in sorted(set(tuple(x) for x in found.values())):
            print('axioms', list(group))
            print('  ', ' '.join(k for k in names if found[k] == list(group)))
        print(len(names)-1, 'local theorems and the imported massOrder verified')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path)
    parser.add_argument('--donor', type=Path)
    parser.add_argument('--project', type=Path)
    parser.add_argument('--flux', type=Path)
    parser.add_argument('--lean', action='append', default=[])
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('assertions required')
    import sympy
    print('Python', sys.version.split()[0], 'SymPy', sympy.__version__)
    if args.repo:
        verify(args.repo, 'main')
        verify(args.repo, 'port')
    if args.donor:
        verify(args.donor, 'donor')
    if args.flux:
        src = args.flux.read_bytes()
    else:
        root = args.repo or here
        src = run(['git','-C',root,'show',pins['main']['commit']+':'+flux])
    check(src, pins['main']['blobs'][flux])
    print('D11 original Flux.lean', hashlib.sha256(src).hexdigest())
    for cmd in args.lean or ['lean']:
        build(str(Path(cmd).resolve()) if '/' in cmd else cmd, src)
    for f in ('diagnostics.py','basis.py','perturb.py','hessian.py'):
        extra = [str(args.project.resolve())] if f == 'basis.py' and args.project else []
        print('$ python3 -I -B', f, *extra)
        print(run([sys.executable,'-I','-B',f]+extra, cwd=here).decode().strip())
    print('PASS')


if __name__ == '__main__':
    main()
