"""Build the three supplier packets in a fresh directory, using the assembled original YM graph."""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / 'pins.json').read_text())


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def spectral(packet, target):
    data = packet.read_bytes()
    check(digest(data) == PIN['spectral_sha256'], 'spectral SHA256')
    print('spectral SHA256', digest(data))
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        check(z.testzip() is None, 'spectral CRC')
        receipt = json.loads(z.read('RECEIPT.json'))
        for key, val in PIN['spectral'].items():
            check(receipt[key] == val, key)
        for name, meta in receipt['files'].items():
            path = Path(name).relative_to(receipt['path'])
            check(len(path.parts) == 1, name)
            src = z.read(name)
            check(digest(src) == meta['sha256'] and len(src) == meta['bytes'], name)
            if path.suffix == '.lean' or path.name in ['replay.py', 'pins.json']:
                (target / path).write_bytes(src)
    sp = runpy.run_path(str(target / 'replay.py'))
    for key in set(sp['PIN']) - {'readback'}:
        check(PIN[key] == sp['PIN'][key], 'prior pin ' + key)
    return sp


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['frozen', 'actual', 'transport', 'spectral', 'dest']:
        parser.add_argument(name, type=Path)
    for name in ['base', 'donor', 'port', 'later']:
        parser.add_argument('--' + name, type=Path)
    args = parser.parse_args()
    obj = args.dest.resolve()
    obj.mkdir(exist_ok=False)
    args.frozen = args.frozen.resolve()
    lib = '.lake/build/lib/lean'
    paths = [args.frozen / lib]
    paths.extend(args.frozen / '.lake/packages' / k / lib for k in PIN['packages'])
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, [obj]+paths)))
    lean = ['lean', '-j1', '-DwarningAsError=true']
    with tempfile.TemporaryDirectory(prefix='even1655-') as scratch:
        root = Path(scratch)
        trsrc, spsrc = root / 'transport', root / 'spectral'
        trsrc.mkdir()
        spsrc.mkdir()
        sp = spectral(args.spectral, spsrc)
        tr = sp['transport'](args.transport, trsrc)
        args.supplier, pf = tr['unpack'](args.actual, root)
        supplier = pf['verify'](args)
        for tag in ['frozen', 'donor', 'later']:
            d = getattr(args, tag)
            if d is None:
                continue
            for name, sha in PIN['extra_ym'].items():
                check(digest((d / name).read_bytes()) == sha, tag + '/' + name)
            print(tag, 'additional original files', len(PIN['extra_ym']))

        def compile_one(name, cwd):
            return pf['run'](lean + ['-o', str(obj / (name + '.olean')), name + '.lean'],
                             cwd=cwd, env=env)

        for name, src in supplier.items():
            (root / (name + '.lean')).write_bytes(src)
            check(not compile_one(name, root), name)
            print('supplier', name, digest(src))
        for cwd, modules in [(root, pf['LOCAL'] + ['Direct', 'Wilson', 'LatticeClient', 'LinkSigns']),
                             (trsrc, tr['MODULES']), (spsrc, sp['LOCAL'])]:
            count = 0
            for name in modules:
                log = compile_one(name, cwd)
                code = (cwd / (name + '.lean')).read_text()
                with contextlib.redirect_stdout(io.StringIO()):
                    _, n = pf['audit'](name, code, log)
                print('dependency', name, 'audits', n, 'output SHA256', digest(log.encode()))
                count += n
            print('dependency modules', len(modules), 'audits', count)
        code = 'import Sector\n' + ''.join('#print axioms ' + key + '\n' for key in sp['ORIGINAL'])
        log = pf['run'](lean + ['--stdin'], cwd=root, env=env, stdin=code)
        pf['audit']('original YM', code, log)
    objects = {p.name: digest(p.read_bytes()) for p in sorted(obj.glob('*.olean'))}
    check(len(objects) == 49, 'dependency count')
    metadata = dict(paths=list(map(str, paths)), objects=objects, pins=digest((HERE/'pins.json').read_bytes()))
    (obj/'build.json').write_text(json.dumps(metadata, sort_keys=True, indent=2)+'\n')
    print('PASS', len(objects), 'newly compiled supplier objects')


if __name__ == '__main__':
    main()
