from pathlib import Path
import hashlib,json,os,re,subprocess,time
out=Path(__file__).resolve().parent
r=out.parent
name='ActualOldNativeOwnerLiteralT0AllInnerValueReserve432'
s=out/(name+'.lean')
o=out/(name+'.olean')
log=out/(name+'.log')
rec=out/(name+'.receipt.json')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10'
paths=[out,r/"root-seed-owner-literal-t0-local-value-v5",r/'root-seed-owner-local-count-reentry-v2',r/'root-seed-owner-local-value-reserve-v5',r/'author-presum-lane/mixed-jets-native/owner-literal-t0-weak-mismatch-priority10-extras/20270102-031604',r/'author-presum-lane/mixed-jets-native/owner-literal-t0-weak-mismatch-priority10-runs/20270102-030929',r/'root-seed-owner-carry-max-v5',r/'root-seed-owner-actual-affected-joint-v6',r/'root-seed-owner-signed-fine-closures-v5',r/'root-seed-owner-actual-flag-cover-v3',r/'root-seed-owner-box-stage-card',r/'root-seed-owner-no-large-box-v4',r/'root-seed-owner-scheduled-pre',r/'root-seed-owner-original-pre-scalar',r/'root-seed-owner-actual-delayed-v5',r/'root-seed-owner-inner-coarse-count',r/'root-seed-owner-inner-chosen-aggregate-v5',r/'root-seed-owner-inner-chosen-fine',r/'root-seed-owner-inner-chosen-noise',r/'root-seed-owner-chosen-image-deceq',r/'root-seed-owner-chosen-flag-same-sites-v8',r/'root-seed-owner-generic-chosen-witness',r/'root-seed-owner-flag-incidence-generic-v3',r/'root-seed-owner-flag-caps-v3',r/'root-seed-owner-count-budget',r/'root-seed-owner-affected-count-v3',r/'root-seed-owner-signed-affected-input-v5',r/'root-seed-owner-local-box-provider-v3',r/'root-seed-owner-local-box-v4',r/'root-seed-owner-registered-geometry',r/'root-seed-owner-local-elig-v6',r/'root-seed-owner-local-likelihood',r/'root-seed-owner-generic-local-elig-sites',r/'root-seed-owner-generic-local-elig-v2',r/'root-seed-owner-local-profile',r/'root-seed-owner-signed-box-chord-v2',r/'root-seed-owner-coarse-disjunctive-v3',r/'root-seed-owner-coarse-box-closure-v2',r/'root-seed-owner-direct-box-own',r/'root-seed-owner-scheduled-affected-caps-v2',r/'root-seed-owner-affected-joint-v4',r/'root-seed-owner-signed-box-mass-v3',r/'root-seed-owner-signed-mixed-rows-v3',r/'root-seed-owner-output-bad',r/'root-seed-owner-coherent-value-closure',r/'root-seed-owner-noise-chord',r/'root-seed-owner-h200-inner',r/'root-seed-owner-box-distance-v4',r/'root-seed-owner-inner-strong-noise',r/'root-seed-owner-hflag',r/'root-seed-owner-signed-box-split',r/'root-seed-owner-inner-strong-fine',r/'root-seed-owner-signed-incidence-v2',r/'root-seed-owner-signed-incidence',base/'objects',r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
def op(m):
 rel=Path(*m.split('.')).with_suffix('.olean')
 return next(p/rel for p in paths if (p/rel).is_file())
imps=re.findall(r'^import\s+(\S+)',s.read_text(),re.M)
pin={m:sha(op(m)) for m in imps};src=sha(s);start=time.monotonic()
with log.open('xb') as f:
 rc=subprocess.run([str(r/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(o),str(s)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600).returncode
assert src==sha(s) and pin=={m:sha(op(m)) for m in imps}
assert not rc and o.is_file() and o.stat().st_size
report=log.read_text()
assert not re.search(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses\s+[`\'"]?sorry\b',report,re.I)
assert report.count('depends on axioms: [propext,')==1 and report.count('Classical.choice,')==1 and report.count('Quot.sound]')==1
receipt=dict(module=name,sourceSHA256=src,objectSHA256=sha(o),logSHA256=sha(log),directImportObjects=pin,exit=rc,wallSeconds=time.monotonic()-start)
rec.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n');print(json.dumps(receipt,sort_keys=True))
