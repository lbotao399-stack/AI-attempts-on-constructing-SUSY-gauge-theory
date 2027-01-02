from pathlib import Path
import hashlib,json,re,subprocess,os,time
out=Path(__file__).resolve().parent;r=out.parent
base=r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(base/'source-pins.json')=='ad031d950970762504b19233c9f6df901ba8225315a20abd6940158c05d20fc4'
expected={
'ActualOldNativeSelectedNoiseSeedClearance432':'63ff3c0949b3c2fd1ac2f63a913350efa3359f82137fa8bbf185479cb3932c51',
'ActualPaperSelectedFineSeedClearance432':'df5e4cee7096f9ebec51c3b63784784cd52f12ac3250e65f5feb05cdc63e6af7',
'ActualOldNativeCanonicalSelectedNoInner432':'c845d80bf7219a62a4e65de4c6b056b8da60c7ae8db7657717d89f696e90e3ae'}
basepins={
'ActualOldNativeAllChannelCanonicalSelectedRows432':'3152211de8cfc4dfa703027eded8e86c72c5defa66a6896790c515abb70de790',
'ActualOldNativeAllChannelDQCanonicalRadius432':'8027d811c7685d839a0e3de5b37fd4f61f60f30b4053029076f0ccf686caf7f0',
'ActualOldNativeAllChannelSupportRadius432':'8585b18fcae0031ae48c5c24acf7ce33a90e954074cbbe4f38a4aefcfdaadf39'}
for m,h in basepins.items():assert sha(base/'objects'/(m+'.olean'))==h
assert sha(base/'objects/ActualOldNativeAllChannelHeldEnergyBank432.olean').startswith('7bbed1f4')
assert sha(base/'objects/OriginalActualInnerUnionReserve851.olean').startswith('53846ad2')
paths=[out,base/'objects',r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
fail=re.compile(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses\s+[`\'"]?sorry\b',re.I)
def obj(m):
 rel=Path(*m.split('.')).with_suffix('.olean');return next((d/rel for d in paths if (d/rel).is_file() and (d/rel).stat().st_size),None)
def result(x):
 with (out/'results.jsonl').open('a') as f:f.write(json.dumps(x,sort_keys=True)+'\n')
 print(x['status'],x['module'],x.get('objectSHA256',''),flush=True)
for m,h in expected.items():
 p=out/(m+'.lean');assert sha(p)==h;imp=re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
 missing=[x for x in imp if obj(x) is None]
 if missing:result(dict(module=m,status='BLOCKED',missing=missing));continue
 pin={x:sha(obj(x)) for x in imp};o=out/(m+'.olean');log=out/(m+'.log');rec=out/(m+'.receipt.json')
 assert not o.exists() and not log.exists() and not rec.exists()
 print('RUN',m,h,flush=True);start=time.monotonic()
 with log.open('xb') as f:
  try:rc=subprocess.run([str(r/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(o),str(p)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200).returncode
  except subprocess.TimeoutExpired:rc=124
 assert sha(p)==h and pin=={x:sha(obj(x)) for x in imp}
 if rc or fail.search(log.read_text()) or not o.is_file() or not o.stat().st_size:
  result(dict(module=m,status='FAILED',exit=rc,logSHA256=sha(log)));print(log.read_text()[-2200:],flush=True);continue
 o.chmod(0o444);a=dict(module=m,sourceSHA256=h,logSHA256=sha(log),objectSHA256=sha(o),directImportObjects=pin,canonicalBaselinePinSHA256=sha(base/'source-pins.json'),exit=0,wallSeconds=time.monotonic()-start);rec.write_text(json.dumps(a,indent=2,sort_keys=True)+'\n');result(dict(module=m,status='STRICT_PASS',objectSHA256=sha(o),receiptSHA256=sha(rec)))
