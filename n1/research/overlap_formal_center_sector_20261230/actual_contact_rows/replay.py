"""Offline replay, no git writes. The PF archive is trusted only at the pinned hash."""
from pathlib import Path
from hashlib import sha256, sha1
from types import SimpleNamespace
import argparse, base64, contextlib, io, json, os, re, runpy, subprocess, sys, tempfile, zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE/'pins.json').read_text())
CORE = 'Moving Contacts Normal Vary Inverse Bands Derivative Physical Client Kernel AllOrders PinnedContact'.split()
LAST = ['Jets','Concrete']
ALLOWED = {'propext','Classical.choice','Quot.sound'}

def check(q, msg):
    if not q:
        raise ValueError(msg)

def digest(b):
    return sha256(b).hexdigest()

def blob(b):
    return sha1(f'blob {len(b)}\0'.encode() + b).hexdigest()

def run(argv, wd, env):
    p = subprocess.run(argv, cwd=wd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout.strip()

def audit(modules, obj, cmd, env, namespace='Contact1655'):
    names = []
    for name in modules:
        text = (obj/(name+'.lean')).read_text()
        check(not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe)\b', text),name)
        names += re.findall(r'^theorem (\w+)', text, re.M)
    check(len(set(names)) == len(names), 'duplicate theorem')
    code = ''.join('import '+m+'\n' for m in modules)
    code += ''.join('#print axioms '+namespace+'.'+n+'\n' for n in names)
    (obj/'ProofAudit.lean').write_text(code)
    log = run(cmd+['ProofAudit.lean'],obj,env)
    groups = {}
    check(len(log.splitlines()) == len(names),log)
    for line,name in zip(log.splitlines(),names):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
        check(m and m[1] == namespace+'.'+name,line)
        axs = tuple(sorted((m[2] or '').split(', '))) if m[2] else ()
        check(set(axs)<=ALLOWED,line)
        groups.setdefault(axs,[]).append(name)
    print('Audited',len(names),'local theorems')
    for group,ns in groups.items():
        print(', '.join(group) or 'none', '=>', ' '.join(ns))

def build(m, data, cmd, obj, env):
    path = obj/(m+'.lean')
    path.write_bytes(data)
    log = run(cmd+['-o',m+'.olean',path.name],obj,env)
    print('compiled',m,digest(data))
    return log

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('project',type=Path)
    p.add_argument('client',type=Path,help='Exact previous client ZIP or its 76-column Base64 text')
    p.add_argument('lean419',type=Path)
    p.add_argument('--base',type=Path,default=HERE.parents[3])
    p.add_argument('--donor',type=Path)
    p.add_argument('--port',type=Path)
    p.add_argument('--direct',action='store_true',help='Also check optional hook with real YM oleans')
    p.add_argument('--finite-core',action='store_true',help='Omit concrete root theorem specialization')
    a = p.parse_args()
    root = a.project.resolve()
    print('Python',sys.version.split()[0], 'SymPy',__import__('sympy').__version__)
    print('pins',digest((HERE/'pins.json').read_bytes()))
    for f,meta in PIN['main_files'].items():
        data = (a.base/f).read_bytes()
        check(meta == dict(blob=blob(data),sha256=digest(data)),f)
    print('matched',len(PIN['main_files']),'original files against',PIN['base'])
    data = a.client.read_bytes()
    if not data.startswith(b'PK'):
        data = base64.b64decode(b''.join(data.splitlines()),validate=True)
    check(digest(data)==PIN['client_zip_sha256'],'PF archive digest')
    print('previous client',PIN['client']['commit'],digest(data))
    with tempfile.TemporaryDirectory(prefix='contact1655-') as temp:
        work = Path(temp)
        obj = work/'build'
        obj.mkdir()
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            check(z.testzip() is None,'archive CRC')
            z.extractall(work)
        receipt = json.loads((work/'RECEIPT.json').read_text())
        check(all(receipt[k]==v for k,v in PIN['client'].items()),'client tree')
        for f,h in receipt['files'].items():
            b = (work/f).read_bytes()
            check(blob(b)==h['oid'] and digest(b)==h['sha256'],f)
        prev = work/receipt['path']
        loader = runpy.run_path(str(prev/'replay.py'))
        opts = SimpleNamespace(frozen=root, supplier=work/'dependencies/pfaffian.zip',
            base=a.base, donor=a.donor,port=a.port,later=None)
        inputs = loader['verify'](opts)
        flags = ['-j1','-DwarningAsError=true']
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(obj))
        cmd = [str(a.lean419.resolve())]+flags
        version = run(cmd[:1]+['--version'],obj,env)
        check(version==PIN['lean419'],'4.19 pin')
        print(version)
        check(not build('Moving',(HERE/'Moving.lean').read_bytes(),cmd,obj,env),'4.19 output')
        audit(['Moving'],obj,cmd,env)
        cmd = ['lean']+flags
        libs = [root]+[root/'.lake/packages'/name for name in PIN['packages']]
        env['LEAN_PATH'] = os.pathsep.join(map(str,[obj]+[d/'.lake/build/lib/lean' for d in libs]))
        print('lean flags',flags)
        for m,b in inputs.items():
            check(not build(m,b,cmd,obj,env),m)
        src = runpy.run_path(str(prev/'slice.py'))['source'](root).encode()
        check(digest(src)==PIN['selected_declarations_sha256'],'source declarations')
        def dependency(m,b):
            log = build(m,b,cmd,obj,env)
            with contextlib.redirect_stdout(io.StringIO()):
                t,n = loader['audit'](m,b.decode(),log)
            print(' prior theorems',t,'axiom checks',n)
        for m in loader['LOCAL']:
            dependency(m,(prev/(m+'.lean')).read_bytes())
        dependency('PFSlice',src)
        names = CORE if a.finite_core else CORE+LAST
        for m in names:
            log = build(m,(HERE/(m+'.lean')).read_bytes(),cmd,obj,env)
            check(not log,log)
        audit(names,obj,cmd,env)
        if a.direct:
            check(not a.finite_core,'--direct requires Jets')
            for m in ['Direct','Wilson','LatticeClient']:
                dependency(m,(prev/(m+'.lean')).read_bytes())
            dependency('YMHook',(HERE/'YMHook.lean.in').read_bytes())
        else:
            print('Source declarations checked separately. YMHook and full YM imports NOT checked.')
        print('contact_checks.py',digest((HERE/'contact_checks.py').read_bytes()))
        print(run([sys.executable,'-I','-B','contact_checks.py'],HERE,env))
        print('PASS', 'core without Jets and Concrete' if a.finite_core else 'polynomial and moving rows')

if __name__=='__main__':
    main()
