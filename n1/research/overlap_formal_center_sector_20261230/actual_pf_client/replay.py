"""Offline verification. Supply already prepared pinned checkouts and build objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / 'pins.json').read_text())
SUPPLIER = ['Majorana', 'Ordered', 'Laplace']
LOCAL = ['Signs', 'PFCore', 'Coordinate', 'Charge', 'Orientation', 'Flow', 'Exponential',
         'Action', 'Unique', 'Source', 'Polynomial', 'Flat', 'FullSlots']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def check(p, message):
    if not p:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(argv, cwd=HERE, env=None, stdin=None):
    r = subprocess.run(argv, cwd=cwd, env=env, text=True, input=stdin, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if r.returncode != 0:
        print(r.stdout, end='')
        raise SystemExit(r.returncode)
    return r.stdout.strip()

def files(tag, root):
    manifest = PIN[tag + '_files']
    for f, h in manifest.items():
        check(digest((root / f).read_bytes()) == h, f'{tag}/{f}')
    print(tag, 'SHA256 verified', len(manifest))

def verify(args):
    version = run(['lean', '--version'])
    check(version == PIN['lean'], version)
    print(version)
    for tag in ['base', 'donor', 'port', 'later', 'frozen']:
        root = getattr(args, tag)
        if root is not None:
            files(tag, root)
    for name, rev in sorted(PIN['packages'].items()):
        package = args.frozen / '.lake/packages' / name
        check(run(['git','rev-parse','HEAD'], package) == rev, name)
        check(not run(['git','status','--porcelain','-uno'], package), name + ' tracked changes')
    print('manifest pins verified', len(PIN['packages']), 'mathlib', PIN['packages']['mathlib'])
    check(digest(args.supplier.read_bytes()) == PIN['supplier_zip_sha256'], 'supplier ZIP')
    with zipfile.ZipFile(args.supplier) as z:
        check(z.testzip() is None, 'ZIP CRC')
        revision = json.loads(z.read('revision.json'))
        for key, val in PIN['supplier'].items():
            check(revision[key] == val, key)
        print('supplier ZIP SHA256', PIN['supplier_zip_sha256'])
        result = {}
        for m in SUPPLIER:
            key = revision['path'] + '/' + m + '.lean'
            data = z.read(key)
            blob = hashlib.sha1(('blob %d\0' % len(data)).encode() + data).hexdigest()
            check(blob == revision['git_blobs'][key], m + ' Git blob')
            result[m] = data
    return result

def audit(tag, code, log):
    expected = re.findall(r'^#print axioms (\S+)', code, re.M)
    proved = re.findall(r'^theorem (\w+)', code, re.M)
    check(set(proved) <= set(expected), tag + ' theorem audit missing')
    lines = log.splitlines()
    check(len(expected) == len(lines), tag + ' unexpected Lean output: ' + log)
    for name, line in zip(expected, lines):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        check(m and m[1].split('.')[-1] == name.split('.')[-1], line)
        check(set(m[2].split(', ')) <= ALLOWED, line)
    print(tag, 'theorems', len(proved), 'audited declarations', len(expected))
    print(log)
    return len(proved), len(expected)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frozen', type=Path, help='assembled project with its .lake build')
    parser.add_argument('supplier', type=Path, help='original compact supplier zip')
    for name in ('base','donor','port','later'):
        parser.add_argument('--'+name, type=Path, help='optional checkout for digest verification')
    parser.add_argument('--direct', action='store_true', help='require the original YM import')
    args = parser.parse_args()
    args.frozen = args.frozen.resolve()
    inputs = verify(args)
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    # A manually pinned path avoids Lake auto-updating the dependency graph in offline runs.
    with tempfile.TemporaryDirectory(prefix='pf1655-') as d:
        obj = Path(d)
        build = '.lake/build/lib/lean'
        paths = [obj, args.frozen / build]
        paths += [args.frozen / '.lake/packages' / name / build for name in PIN['packages']]
        env['LEAN_PATH'] = os.pathsep.join(str(p) for p in paths)
        lean = ['lean', '-j1', '-DwarningAsError=true']
        counts = []
        for m, data in inputs.items():
            (obj / (m + '.lean')).write_bytes(data)
            log = run(lean + ['-o', m + '.olean', m + '.lean'], cwd=obj, env=env)
            check(log == '', log)
            print('compiled supplier', m, digest(data))
        for m in LOCAL:
            log = run(lean + ['-o', str(obj / (m + '.olean')), m + '.lean'], env=env)
            counts.append(audit(m, (HERE / (m+'.lean')).read_text(), log))
        source = runpy.run_path(str(HERE / 'slice.py'))['source'](args.frozen)
        print('SHA256 declaration input', digest(source.encode()))
        counts.append(audit('slice', source, run(lean + ['--stdin'], env=env, stdin=source)))
        if args.direct:
            for m in ['Direct', 'Wilson', 'LatticeClient', 'LinkSigns']:
                log = run(lean + ['-o',str(obj / (m+'.olean')),m+'.lean'], env=env)
                counts.append(audit(m, (HERE / (m+'.lean')).read_text(), log))
        else:
            print('YM import NOT tested in this mode')
        print('totals', sum(t for t,_ in counts), 'theorems', sum(a for _,a in counts), 'audits')
    print(run([sys.executable,'-I','-B','exact.py']))
    print('PASS', 'with YM import' if args.direct else 'finite client and source declarations')

if __name__ == '__main__':
    main()
