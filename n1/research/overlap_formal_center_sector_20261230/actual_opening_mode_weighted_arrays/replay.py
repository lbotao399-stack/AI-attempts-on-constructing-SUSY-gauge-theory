"""Offline, read-only verification of the pinned assembly and archived suppliers."""
from pathlib import Path
from types import SimpleNamespace
import argparse, base64, hashlib, io, json, os, re, runpy, subprocess, sys, tempfile, zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / 'pins.json').read_bytes())
CONTACT = 'Moving Contacts Normal Vary Inverse Bands Derivative Physical Client Kernel AllOrders Jets'.split()
FINITE = 'GaugeBase GaugeSeries GaugeRows GaugeContact GaugeTrace GaugeCuts'.split()
MEASURE = 'BochnerLayer GaugeAverage'.split()
DIRECT = 'GaugeLift GaugePolar GaugeTags GaugeHaar GaugeSum'.split()
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(q, msg):
    if not q:
        raise ValueError(msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()


def run(argv, wd, env):
    p = subprocess.run(argv, cwd=wd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout.strip()


def packet(tag, path, work):
    info = PIN[tag]
    b = path.read_bytes()
    if not b.startswith(b'PK'):
        b = base64.b64decode(b''.join(b.splitlines()), validate=True)
    check(digest(b) == info['sha256'], 'packet '+tag)
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        check(not z.testzip(), 'CRC '+tag)
        h = json.loads(z.read('RECEIPT.json'))
        for k in ('base','commit','tree','lane_tree'):
            check(info[k] == h[k], (tag,k))
        check(info['base'] == PIN['base']['commit'], tag+' main')
        check(info['path'] == h.get('path', h.get('lane')),tag+' path')
        for line in z.read('SHA256SUMS').decode().splitlines():
            sha, name = line.split('  ', 1)
            check(digest(z.read(name)) == sha, name)
        z.extractall(work/tag)
    lane = work/tag/info['path']
    raw = (lane/'pins.json').read_bytes()
    check(digest(raw) == info['pins_sha256'], tag+' pins')
    p = json.loads(raw)
    for k in ('base','frozen','donor','packages','lean','supplier','supplier_zip_sha256'):
        check(p[k] == PIN[k],tag+' dependency '+k)
    if tag == 'complement':
        check(p['opening'] == PIN['opening'],'complement shared opening')
    if tag in ('opening','complement'):
        check(p['higher'] == PIN['higher'],'opening shared higher')
    if tag in ('higher','opening','complement'):
        check(p['moments'] == PIN['moments'],'higher shared moments')
    if tag in ('complement','opening','higher','moments'):
        for k in ('client','contact','support','integral','spectral'):
            check(p[k]==PIN[k],tag+' shared '+k)
    if tag == 'integral':
        for k in ('client','contact','support'):
            check(p[k]==PIN[k],tag+' shared '+k)
    if tag == 'spectral':
        check(p['transport_sha256']==PIN['support']['sha256'],'spectral support digest')
        for k,v in p['transport'].items():
            check(v==PIN['support'][k],'shared support '+k)
    if tag not in ('client','integral','moments','higher','opening','complement'):
        key = 'actual' if tag in ('support','spectral') else 'client'
        for k,v in p[key].items():
            check(v == PIN['client'][k],tag+' client '+k)
        check(p['actual_sha256' if tag in ('support','spectral') else 'client_zip_sha256'] ==
              PIN['client']['sha256'], tag+' shared ZIP')
    print(tag,info['commit'],info['lane_tree'],digest(b))
    return lane


def output_check(log, expected):
    lines = log.splitlines()
    check(len(lines) == len(expected), 'unexpected output '+log)
    used = set()
    for line,name in zip(lines,expected):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
        check(m and m[1].split('.')[-1] == name.split('.')[-1], (line,name))
        used.update((m[2] or '').split(', ') if m[2] else ())
    check(used <= ALLOWED,used)
    return used


def main():
    a = argparse.ArgumentParser(description=__doc__)
    for n in ('project','client','contact','support','integral','spectral','moments','higher','opening','complement','lean419'):
        a.add_argument(n, type=Path)
    a.add_argument('--base',type=Path,default=HERE.parents[3])
    a.add_argument('--port',type=Path)
    a.add_argument('--donor',type=Path)
    args = a.parse_args()
    print('Python',sys.version.split()[0], 'SymPy',__import__('sympy').__version__)
    print('level','full','pins SHA256',digest((HERE/'pins.json').read_bytes()))
    for f,meta in PIN['main_files'].items():
        b = (args.base/f).read_bytes()
        check(meta == dict(blob=blob(b),sha256=digest(b)),f)
    print('main files',len(PIN['main_files']),PIN['base'])
    with tempfile.TemporaryDirectory(prefix='gauge1655-') as tmp:
        work = Path(tmp)
        obj = work/'obj'
        obj.mkdir()
        pf,contact,support,integral,spectral,moments,higher,opening,complement = (packet(n,getattr(args,n),work)
            for n in ['client','contact','support','integral','spectral','moments','higher','opening','complement'])
        root = args.project.resolve()
        for f,h in json.loads((spectral/'pins.json').read_bytes())['extra_ym'].items():
            check(digest((root/f).read_bytes())==h,'extra YM '+f)
        loader = runpy.run_path(str(pf/'replay.py'))
        opts = SimpleNamespace(frozen=root, supplier=work/'client/dependencies/pfaffian.zip',
            base=args.base, donor=args.donor,port=args.port,later=None)
        supplied = loader['verify'](opts)
        env = dict(os.environ, LEAN_NUM_THREADS='1',LEAN_PATH=str(obj))
        flags = ['-j1','-DwarningAsError=true']
        print('lean flags',flags)
        cmd = [str(args.lean419.resolve())]+flags
        version = run(cmd[:1]+['--version'],obj,env)
        check(version == PIN['lean419'],version)
        print(version)
        source419 = contact/'Moving.lean'
        code419 = source419.read_text()
        audit419 = re.findall(r'^theorem (\w+)',code419,re.M)
        f419 = obj/'Previous419.lean'
        f419.write_text(code419 + ''.join('\n#print axioms Contact1655.'+n for n in audit419)+'\n')
        axes = output_check(run(cmd+[f419.name],obj,env),audit419)
        print('4.19 archived Moving audits',len(audit419),sorted(axes))
        cmd = ['lean']+flags
        libs = [root]+[root/'.lake/packages'/k for k in PIN['packages']]
        env['LEAN_PATH'] = os.pathsep.join(map(str,[obj]+[d/'.lake/build/lib/lean' for d in libs]))
        counts = dict(modules=0,theorems=0,local_theorems=0,checks=0)
        used = set()

        def build(m,code,namespace=None):
            check(not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe)\b',code),m)
            names = re.findall(r'^(?:private )?(?:theorem|lemma) (\w+)',code,re.M)
            expected = re.findall(r'^#print axioms (\S+)',code,re.M)
            body = code
            if namespace:
                for n in names:
                    if n not in expected:
                        body += '\n#print axioms '+namespace+'.'+n
                        expected.append(n)
            if expected or namespace:
                check(set(names) <= {n.split('.')[-1] for n in expected},'coverage '+m)
            file = obj/(m+'.lean')
            check(not file.exists(),m+' collision')
            file.write_text(body+'\n')
            log = run(cmd+['-o',m+'.olean',file.name],obj,env)
            used.update(output_check(log,expected))
            counts['modules'] += 1
            counts['checks'] += len(expected)
            counts['theorems'] += len(names)
            if namespace == 'Array1655':
                counts['local_theorems'] += len(names)
            print('compiled',m,digest(code.encode()),'audits',len(expected))
            if namespace == 'Array1655' and log:
                print(log)

        for m,b in supplied.items():
            build(m,b.decode(),'Majorana1655')
        for m in loader['LOCAL']:
            build(m,(pf/(m+'.lean')).read_text())
        for m in CONTACT:
            build(m,(contact/(m+'.lean')).read_text(),'Contact1655')
        for m in FINITE + MEASURE:
            build(m,(integral/(m+'.lean')).read_text(),'Gauge1655')
        for m in ['Direct','Wilson','LatticeClient','LinkSigns']:
            build(m,(pf/(m+'.lean')).read_text())
        for m in runpy.run_path(str(support/'replay.py'))['MODULES']:
            build(m,(support/(m+'.lean')).read_text())
        for m in DIRECT:
            build(m,(integral/(m+'.lean')).read_text(),'Gauge1655')
        check(set(FINITE+MEASURE+DIRECT) == {p.stem for p in integral.glob('*.lean')},
              'full module inventory')
        for m in 'Diagonal Pair Power ExpansionPoly Kramers Modes LatticeModes Factor Vacuum'.split():
            build(m,(spectral/(m+'.lean')).read_text(),'Actual1655.Spectral')
        modules = 'MomentHaar MomentPoint MomentSpectral MomentBound MomentEvent'.split()
        check(set(modules)=={p.stem for p in moments.glob('*.lean')},'moment inventory')
        for m in modules:
            build(m,(moments/(m+'.lean')).read_text(),'Moment1655')
        new = 'HigherSpectral HigherHeat HigherFilter HigherLaw'.split()
        check(set(new)=={p.stem for p in higher.glob('*.lean')},'higher inventory')
        for m in new:
            build(m,(higher/(m+'.lean')).read_text(),'Higher1655')
        lane = 'Response Coverage'.split()
        check(set(lane)=={p.stem for p in opening.glob('*.lean')},'opening inventory')
        for m in lane:
            build(m,(opening/(m+'.lean')).read_text(),'Opening1655')
        own = 'Checker Payment'.split()
        check(set(own)=={p.stem for p in complement.glob('*.lean')},'complement inventory')
        for m in own:
            build(m,(complement/(m+'.lean')).read_text(),'Complement1655')
        ours = 'ArrayFrame ArrayTilt'.split()
        check(set(ours)=={p.stem for p in HERE.glob('*.lean')},'array inventory')
        for m in ours:
            build(m,(HERE/(m+'.lean')).read_text(),'Array1655')
        print('audit counts',counts,'axioms',sorted(used))
        print('PASS','full')


if __name__ == '__main__':
    main()
