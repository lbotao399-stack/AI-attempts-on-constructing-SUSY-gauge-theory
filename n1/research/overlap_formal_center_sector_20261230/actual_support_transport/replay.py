"""Replay the two finite gateways offline against original assembled YM modules."""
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
MODULES = ['TensorBound', 'Pauli', 'Rotate', 'FieldBasis', 'FockTransport',
           'Collar', 'Gate', 'Support', 'Integral', 'Extract', 'Coefficients']


def check(ok, what):
    if not ok:
        raise ValueError(what)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unpack(packet, old):
    raw = packet.read_bytes()
    check(digest(raw) == PIN['actual_sha256'], 'prior packet SHA256')
    print('actual_pf_client ZIP SHA256', digest(raw))
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        check(z.testzip() is None, 'prior packet CRC')
        meta = json.loads(z.read('RECEIPT.json'))
        for k, v in PIN['actual'].items():
            check(meta[k] == v, k)
        for name, info in meta['files'].items():
            path = Path(name).relative_to(meta['path'])
            check(len(path.parts) == 1, name)
            data = z.read(name)
            check(digest(data) == info['sha256'] and len(data) == info['bytes'], name)
            if path.suffix == '.lean' or path.name in ['replay.py', 'pins.json']:
                (old / path).write_bytes(data)
        supplier = old / 'pfaffian.zip'
        supplier.write_bytes(z.read('dependencies/pfaffian.zip'))
    # Only the pinned sibling verifier is loaded. No donor definitions are regenerated.
    pf = runpy.run_path(str(old / 'replay.py'))
    for key in set(PIN) - {'actual', 'actual_sha256', 'readback'}:
        check(PIN[key] == pf['PIN'][key], 'pin mismatch ' + key)
    return supplier, pf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frozen', type=Path, help='assembled P with pinned .lake project build')
    parser.add_argument('packet', type=Path, help='exact actual_pf_client ZIP')
    for name in ['base', 'port', 'donor', 'later']:
        parser.add_argument('--' + name, type=Path, help='extra source checkout to verify')
    args = parser.parse_args()
    args.frozen = args.frozen.resolve()
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    with tempfile.TemporaryDirectory(prefix='transport1655-') as temp:
        obj = Path(temp)
        args.supplier, pf = unpack(args.packet, obj)
        inputs = pf['verify'](args)
        lib = '.lake/build/lib/lean'
        paths = [obj, args.frozen / lib]
        paths.extend(args.frozen / '.lake/packages' / k / lib for k in PIN['packages'])
        env['LEAN_PATH'] = os.pathsep.join(map(str, paths))

        def compile_lean(name, path):
            cmd = ['lean', '-j1', '-DwarningAsError=true', '-o',
                   str(obj / (name + '.olean')), name + '.lean']
            return pf['run'](cmd, cwd=path, env=env)

        for name, src in inputs.items():
            (obj / (name + '.lean')).write_bytes(src)
            check(not compile_lean(name, obj), 'supplier output ' + name)
            print('supplier', name, digest(src))
        dep = pf['LOCAL'] + ['Direct', 'Wilson', 'LatticeClient', 'LinkSigns']
        count = 0
        for name in dep:
            log = compile_lean(name, obj)
            code = (obj / (name + '.lean')).read_text()
            with contextlib.redirect_stdout(io.StringIO()):
                _, n = pf['audit'](name, code, log)
            count += n
            print('prior', name, 'audits', n, 'output SHA256', digest(log.encode()))
        print('prior modules', len(inputs) + len(dep), 'audits', count)

        check(set(MODULES) == {f.stem for f in HERE.glob('*.lean')}, 'Lean module inventory')
        total = 0
        for name in MODULES:
            code = (HERE / (name + '.lean')).read_text()
            check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), name)
            decls = re.findall(r'^(?:private )?(?:theorem|lemma) (\w+)', code, re.M)
            audited = re.findall(r'^#print axioms (\w+)', code, re.M)
            check(sorted(decls) == sorted(audited) and len(set(decls)) == len(decls), name)
            log = compile_lean(name, HERE)
            _, n = pf['audit'](name, code, log)
            total += n
        print('transport modules', len(MODULES), 'theorems incl. private', total, 'audits', total)
    print(subprocess.check_output([sys.executable, '-I', '-B', 'check.py'], cwd=HERE,
                                  text=True).strip())
    print('PASS original YM import, support, Pauli transport, fixed-row coefficient integrals')


if __name__ == '__main__':
    main()
