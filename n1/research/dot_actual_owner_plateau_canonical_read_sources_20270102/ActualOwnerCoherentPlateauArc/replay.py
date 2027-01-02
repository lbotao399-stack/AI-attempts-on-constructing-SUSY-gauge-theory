from pathlib import Path
import hashlib,json,re,subprocess,os,time
out=Path(__file__).resolve().parent;r=out.parent
base=r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(base/'source-pins.json')=='ad031d950970762504b19233c9f6df901ba8225315a20abd6940158c05d20fc4'
expected={'ActualOldNativeCanonicalHeldTreeAllReadsOne432': 'fc9125f01c96ae0d9952d525c965eeb19e40ef18f22656a09026125be26822c2', 'ActualOldNativeCanonicalHeldLocalRelativeCopy432': 'eaa606c34fb4a3ddbfbb5b032f0fda0ba53f1a1cd53ae0d8cd3e7ab4e2f09e82', 'ActualOldNativeFrozenCompactLogReentry432': '2d0b5b3a1d736405b475219335a3b7d1decd401d28f1cc57390cb505f7b3d1db', 'ActualOldNativeFrozenPlateauPhysicalExp432': '47b6ec0be759f8bd2013577e9ba75d338dd201b180f75869648cd76681a8a5db', 'ActualOldNativeFrozenPlateauComponentPrice432': '4dbeb0f4f375cfaaa324bad554db8bd16c1b51a7b32101e4e377de41d964a586', 'ActualOldNativeHeldFrozenPlateauRead432': '175652ae3dd41f50f252ae9a57d01b565d0712d0cd04eec0683cf64c1fdec8bd', 'ActualOldNativeLocalReadRestrictionCore432': '7c7fe222cd6a56279a5d6939b507894944a5b2c225098cd26dad30a428545d13', 'ActualOldNativeHeldFrozenPlateauLocalArc432': '5c88e25284a2646c8f0aafacf6aec22cb022fd109d0f6ddbb63132f1b8138c57', 'ActualOldNativeOwnerLocalHeldPlateauArc432': '7d8a8a1990058a2ad607c8a831bd0d41cb2ec6013d6f0041085d3a1de91be826'}
basepins={
'ActualOldNativeAllChannelCanonicalSelectedRows432':'3152211de8cfc4dfa703027eded8e86c72c5defa66a6896790c515abb70de790',
'ActualOldNativeAllChannelDQCanonicalRadius432':'8027d811c7685d839a0e3de5b37fd4f61f60f30b4053029076f0ccf686caf7f0',
'ActualOldNativeAllChannelSupportRadius432':'8585b18fcae0031ae48c5c24acf7ce33a90e954074cbbe4f38a4aefcfdaadf39'}
for m,h in basepins.items():assert sha(base/'objects'/(m+'.olean'))==h
assert sha(base/'objects/ActualOldNativeAllChannelHeldEnergyBank432.olean').startswith('7bbed1f4')
assert sha(base/'objects/OriginalActualInnerUnionReserve851.olean').startswith('53846ad2')
paths=[out,r/'root-seed-owner-eq106-local-reads',r/'root-seed-owner-h200-strong-fine-v6-wide',r/'root-seed-owner-h200-noise-wide',r/'root-seed-owner-local-coordinate-v3',r/'root-seed-owner-h200-inner-wide',r/'root-seed-owner-noise-chord',r/'root-seed-owner-h200-inner',r/'root-seed-owner-signed-incidence-v2',r/'root-seed-owner-signed-incidence',base/'objects',r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),r/'toolchain/lib/lean']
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
