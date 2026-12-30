"""Verify and replay against the pinned, prebuilt, original YM graph offline."""
import argparse
import contextlib
import hashlib
import io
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
LOCAL = ['Modes', 'Diagonal', 'Pair', 'Power', 'ExpansionPoly', 'Kramers',
         'LatticeModes', 'Factor', 'Supported', 'Vacuum', 'Counting',
         'Free', 'Partition', 'Leading', 'Bounds', 'Chiral', 'TraceIndex', 'Sector']
ORIGINAL = ['YM.CF.Fock.pf_square', 'YM.CF.Fock.volume', 'YM.CF.Lat.periodic_K',
            'YM.CF.WilsonFrame.gw', 'YM.CF.Lat.band', 'YM.CF.Safe.polar_square']


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def transport(packet, root):
    data = packet.read_bytes()
    check(digest(data) == PIN['transport_sha256'], 'transport SHA256')
    print('transport SHA256', digest(data))
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        check(z.testzip() is None, 'transport CRC')
        receipt = json.loads(z.read('RECEIPT.json'))
        for key, val in PIN['transport'].items():
            check(receipt[key] == val, key)
        for name, meta in receipt['files'].items():
            path = Path(name).relative_to(receipt['path'])
            check(len(path.parts) == 1, name)
            src = z.read(name)
            check(digest(src) == meta['sha256'] and len(src) == meta['bytes'], name)
            if path.suffix == '.lean' or path.name in ['replay.py', 'pins.json']:
                (root / path).write_bytes(src)
    tr = runpy.run_path(str(root / 'replay.py'))
    for key in set(tr['PIN']) - {'readback'}:
        check(PIN[key] == tr['PIN'][key], 'prior pin ' + key)
    return tr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frozen', type=Path, help='assembled P with .lake build')
    parser.add_argument('actual', type=Path, help='actual_pf_client packet')
    parser.add_argument('transport', type=Path, help='actual_support_transport packet')
    for name in ['base', 'donor', 'port', 'later']:
        parser.add_argument('--' + name, type=Path, help='additional digest check')
    args = parser.parse_args()
    args.frozen = args.frozen.resolve()
    with tempfile.TemporaryDirectory(prefix='spectral1655-') as scratch:
        obj = Path(scratch)
        trsrc = obj / 'transport'
        trsrc.mkdir()
        tr = transport(args.transport, trsrc)
        args.supplier, pf = tr['unpack'](args.actual, obj)
        supplier = pf['verify'](args)
        for tag in ['frozen', 'donor', 'later']:
            root = getattr(args, tag)
            if root is None:
                continue
            for name, sha in PIN['extra_ym'].items():
                check(digest((root / name).read_bytes()) == sha, tag + '/' + name)
            print(tag, 'additional original files', len(PIN['extra_ym']))
        lib = '.lake/build/lib/lean'
        paths = [obj, args.frozen / lib]
        paths.extend(args.frozen / '.lake/packages' / k / lib for k in PIN['packages'])
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, paths)))
        lean = ['lean', '-j1', '-DwarningAsError=true']

        def compile_one(name, cwd):
            return pf['run'](lean + ['-o', str(obj / (name + '.olean')), name + '.lean'],
                             cwd=cwd, env=env)

        for name, src in supplier.items():
            (obj / (name + '.lean')).write_bytes(src)
            check(not compile_one(name, obj), name)
            print('supplier', name, digest(src))
        for cwd, modules in [(obj, pf['LOCAL'] + ['Direct', 'Wilson', 'LatticeClient', 'LinkSigns']),
                             (trsrc, tr['MODULES'])]:
            count = 0
            for name in modules:
                log = compile_one(name, cwd)
                code = (cwd / (name + '.lean')).read_text()
                with contextlib.redirect_stdout(io.StringIO()):
                    _, n = pf['audit'](name, code, log)
                print('dependency', name, 'audits', n, 'output SHA256', digest(log.encode()))
                count += n
            print('dependency modules', len(modules), 'audits', count)
        code = 'import YM.CF.Fock.PfMinor\nimport YM.CF.Lattice.Bare\n' + ''.join(
            '#print axioms ' + key + '\n' for key in ORIGINAL)
        log = pf['run'](lean + ['--stdin'], cwd=obj, env=env, stdin=code)
        pf['audit']('original YM', code, log)
        check(set(LOCAL) == {f.stem for f in HERE.glob('*.lean')}, 'module inventory')
        total = 0
        for name in LOCAL:
            code = (HERE / (name + '.lean')).read_text()
            check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), name)
            decls = re.findall(r'^(?:private )?(?:theorem|lemma) (\w+)', code, re.M)
            audited = re.findall(r'^#print axioms (\w+)', code, re.M)
            check(sorted(decls) == sorted(audited) and len(set(decls)) == len(decls), name)
            _, n = pf['audit'](name, code, compile_one(name, HERE))
            total += n
        print('spectral modules', len(LOCAL), 'theorem audits', total)
    print(subprocess.check_output([sys.executable, '-I', '-B', 'check.py'], cwd=HERE,
                                  text=True).strip())
    print('PASS spectral mass and corrected Haar positivity with original YM imports')


if __name__ == '__main__':
    main()
