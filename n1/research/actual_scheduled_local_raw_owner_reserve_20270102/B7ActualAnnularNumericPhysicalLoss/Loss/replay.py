from pathlib import Path
import hashlib,json,os,re,subprocess,time
out=Path(__file__).resolve().parent
r=out.parent
name='ActualOldNativeAnnularPhysicalLossFromBudget432'
s=out/(name+'.lean')
o=out/(name+'.olean')
log=out/(name+'.log')
rec=out/(name+'.receipt.json')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10'
paths=[out,r/'b7-owner-outer-card-price',r/'b7-owner-annular-log-stage',r/'root-seed-owner-annular-delay-scale-v2',r/'root-seed-owner-annular-taylor-limits-v3',r/'b7-owner-weak-admissions',r/'b7-owner-floor-schedule',r/'root-seed-owner-delayed-actual-stage',r/'root-seed-owner-affected-log-stage-v2',r/'root-seed-owner-delayed-scale-v6',r/'root-seed-owner-delayed-scale-v4',r/'root-seed-owner-delayed-scale-v5',r/'root-seed-owner-delayed-scale-v3',r/'root-seed-owner-actual-original-threshold',r/'root-seed-owner-actual-original-threshold-v2',r/'root-seed-owner-inner-strong-fine',r/'root-seed-owner-signed-incidence-v2',r/'root-seed-owner-signed-incidence',r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10/objects',r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean',r/'b7-owner-outer-card',r/'root-seed-owner-inner-coarse-count',r/'root-seed-owner-output-bad',r/'root-seed-owner-coherent-value-closure',r/'root-seed-owner-noise-chord',r/'root-seed-owner-h200-inner',r/'root-seed-owner-box-distance-v4',r/'root-seed-owner-inner-strong-noise',r/'root-seed-owner-hflag',r/'root-seed-owner-signed-box-split',r/'root-seed-owner-inner-strong-fine',r/'root-seed-owner-signed-incidence-v2',r/'root-seed-owner-signed-incidence',base/'objects',r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean']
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
assert report.count('depends on axioms: [propext,')==1 and report.count('Classical.choice,')==1 and report.count('Quot.sound]')==1
receipt=dict(module=name,sourceSHA256=src,objectSHA256=sha(o),logSHA256=sha(log),directImportObjects=pin,exit=rc,wallSeconds=time.monotonic()-start)
rec.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n');print(json.dumps(receipt,sort_keys=True))
