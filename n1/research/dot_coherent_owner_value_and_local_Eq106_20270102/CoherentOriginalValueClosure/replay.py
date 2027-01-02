from pathlib import Path
import hashlib,json,re,subprocess,os,time
out=Path(__file__).resolve().parent;r=out.parent
base=r/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(base/'source-pins.json')=='ad031d950970762504b19233c9f6df901ba8225315a20abd6940158c05d20fc4'
expected={'OriginalActualGeneratedOwnerClosure851': 'b3a16313af0a57f092fedbf3d52b951c206c108525999759be99eb39309b4ac9', 'OriginalActualLocalOwnerClosureRawSeed851': '8e80a28c12c3da53e4c4712c2272b26d395c7644ed51607e9ba11b759cfa7233', 'OriginalActualFlagCoverFromBox851': '6f44e6038d5f6fcd425e238a69c8e91e50c109a281707e7068d04dc87c067bb8', 'OriginalActualAffectedNativeFineSource851': '1bbde1a201517236ade69dadc8ee5b466fd2ab93484ba288dc821ec2e194f258', 'OriginalActualAffectedNativeFineBound851': '171192cc9d69cc636630c33e366fd0cb605212d913ec466ae5ab6bdd157f53fc', 'OriginalActualAffectedNativeNoiseBound851': '2f73047022ad4dc270be8fa744ba41eabf5ec979774e70caa9ec55365dc68470', 'OriginalActualAffectedLossFromRows851': '407ba30d01304156b3992a6f50d16fde5c761803e40ffb60b6059c4c71439ec7', 'ActualOldLocalAffectedCoarseBoxTransport432': 'b3fc6b6eb839978212a2811be8689da1b651a37195655847e6af982c905cf9f2', 'ActualOldNativeScheduledRegisteredBoundedCarry432': 'b734568a8877e7c187ca945a7ac076c44eee7ce584c31b951472ad48e106de49', 'OriginalActualAnnularAffineReserve851': 'f6afe43629c9c0c032065b16760e41af87ed507b9f944f20f4cb0429fe5413ae', 'OriginalActualAnnularOwnerReserve851': 'a9bddb8eb7b4aeda18568bf5a6c756a247139dafb1846ecf9d3dcd9b56d80847', 'OriginalActualOwnerNativeAnchorAffineBind851': '40e59a2fa14b8bedd94b5f28865d0e6ec1ab1f0ab64b3a252c02e34167c98c2f', 'OriginalActualWeightedAnnularNative851': 'c8f99e19aa0d0af041cbd0ba91279924f6173c86308d2b8d911f993265044d30', 'OriginalActualGeneratedAffineMask851': 'a6f0d76465e9bed1f4fa27d6ea9b29345228c3648d2f0798ae02a1246f1dadc0', 'ActualOldReverseOwnerEnergyReentry432': '8eb83d9f7bc0f1162873fb05ee7a4aec8ad757fa159514dfa737f154fe167cf2', 'ActualInnerChosenSeedCount432': 'd07b3ef068d85d3863cc62fd110bf5b8fbf1512c4d2ac0a2cf1a8b29fbdd936f'}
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
