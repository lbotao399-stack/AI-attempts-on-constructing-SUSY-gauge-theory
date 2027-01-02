from pathlib import Path
import hashlib,json,os,re,subprocess,time
out=Path(__file__).resolve().parent
r=out.parent
name='ActualOldNativeOriginalWeakScalarAdmissions432'
s=out/(name+'.lean')
o=out/(name+'.olean')
log=out/(name+'.log')
rec=out/(name+'.receipt.json')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
def op(m):
 rel=Path(*m.split('.')).with_suffix('.olean')
 return next(p/rel for p in paths if (p/rel).is_file())
imps=re.findall(r'^import\s+(\S+)',s.read_text(),re.M)
pin={m:sha(op(m)) for m in imps};src=sha(s);start=time.monotonic()
with log.open('xb') as f:
 rc=subprocess.run([str(r/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(o),str(s)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=180).returncode
assert src==sha(s) and pin=={m:sha(op(m)) for m in imps}
assert not rc and o.is_file() and o.stat().st_size
report=log.read_text()
assert not re.search(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses\s+[`\'"]?sorry\b',report,re.I)
assert report.count('depends on axioms: [propext,')==3 and report.count('Classical.choice,')==3 and report.count('Quot.sound]')==3
receipt=dict(module=name,sourceSHA256=src,objectSHA256=sha(o),logSHA256=sha(log),directImportObjects=pin,exit=rc,wallSeconds=time.monotonic()-start)
rec.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n');print(json.dumps(receipt,sort_keys=True))
