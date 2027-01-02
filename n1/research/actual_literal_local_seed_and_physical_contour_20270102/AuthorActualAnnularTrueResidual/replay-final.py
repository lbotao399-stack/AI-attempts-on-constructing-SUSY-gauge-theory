from pathlib import Path
import hashlib,json,re,subprocess,os,time,shutil
D=Path(__file__).resolve().parent;lane=D.parent;rest=lane.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
prior=lane/'owner-literal-t0-weak-mismatch-priority10-runs/20270102-030929'
base=rest/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10/objects'
plan=json.loads((D/'owner-literal-t0-weak-mismatch-reentry-thin-plan.json').read_text())
assert sha(base.parent/'source-pins.json')==plan['baselineSourcePinSHA256']=='ad031d950970762504b19233c9f6df901ba8225315a20abd6940158c05d20fc4'
priorPins={}
for r in plan['sourceModules']:
 m=r['module'];rec=prior/(m+'.receipt.json');z=json.loads(rec.read_text());assert z['exit']==0 and z['sourceSHA256']==sha(prior/(m+'.lean'))==r['sha256'] and z['objectSHA256']==sha(prior/(m+'.olean')) and z['logSHA256']==sha(prior/(m+'.log'))
 priorPins[m]=(z['objectSHA256'],sha(rec))
extras=lane/'owner-literal-t0-weak-mismatch-priority10-extras/20270102-031604'
extraPins={}
for rec in extras.glob('*.receipt.json'):
 z=json.loads(rec.read_text());m=z['module'];assert z['exit']==0 and z['objectSHA256']==sha(extras/(m+'.olean')) and z['sourceSHA256']==sha(extras/(m+'.lean'))
 extraPins[m]=(z['objectSHA256'],sha(rec))
assert len(extraPins)==3
rootWide=rest/'root-seed-owner-h200-strong-fine-v6-wide'
wideReceipt=json.loads((rootWide/'ActualOldNativeH200StrongFineWide432.receipt.json').read_text())
rootPaths=[rest/'root-seed-owner-h200-inner-wide',rest/'root-seed-owner-h200-inner',rest/'root-seed-owner-signed-incidence-v2',rest/'root-seed-owner-signed-incidence']
rootEq=rest/'root-seed-owner-eq106-local-reads'
rootEqReceipt=json.loads((rootEq/'ActualOldNativeOwnerLocalEq106Reads432.receipt.json').read_text())
sizePlan=json.loads((D/'owner-annular-size-priority10-source-plan.json').read_text())
assert not sizePlan['unresolved']
rootCarry=rest/'root-seed-owner-coherent-value-closure'
rootCarryReceipt=json.loads((rootCarry/'ActualOldNativeScheduledRegisteredBoundedCarry432.receipt.json').read_text())
assert rootCarryReceipt['exit']==0 and rootCarryReceipt['sourceSHA256']==sizePlan['records'][0]['sha256'] and rootCarryReceipt['objectSHA256']==sha(rootCarry/'ActualOldNativeScheduledRegisteredBoundedCarry432.olean')
prevSize=lane/'owner-annular-size-priority10-runs/20270102-033600'
sizeReceipt={}
for r in sizePlan['records'][1:]:
 m=r['module']; rec=prevSize/(m+'.receipt.json');z=json.loads(rec.read_text()); assert z['exit']==0 and z['sourceSHA256']==r['sha256'] and z['objectSHA256']==sha(prevSize/(m+'.olean'));sizeReceipt[m]=z
sourcePaths={'ActualOldNativeOwnerAnnularTrueResidualPrice432':D/'ActualOldNativeOwnerAnnularTrueResidualPrice432.lean'}
expected={'ActualOldNativeOwnerAnnularTrueResidualPrice432':'ac5bb13c6770117cb8e9cbb7ee8d2ac6fd5a703c8d16f60c99b4f0088fc072da'}
out=lane/'owner-annular-size-priority10-runs'/time.strftime('%Y%m%d-%H%M%S',time.gmtime());out.mkdir(parents=True,exist_ok=False)
lease=lane/'owner-literal-t0-weak-mismatch-priority10.lease';fd=os.open(lease,os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o444);os.write(fd,str(out).encode());os.close(fd)
paths=[out,prevSize,rootCarry,extras,prior,rootEq,rootWide,rest/'root-seed-owner-h200-noise-wide',rest/'root-seed-owner-local-coordinate-v3',rest/'root-seed-owner-noise-chord',*rootPaths,base,rest/'mathlib/.lake/build/lib/lean',*sorted((rest/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),rest/'toolchain/lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
failure=re.compile(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses\s+[`\'"]?sorry\b',re.I)
def resolve(m):
 q=Path(*m.split('.')).with_suffix('.olean')
 return next((d/q for d in paths if (d/q).is_file() and (d/q).stat().st_size),None)
def event(r):
 with (out/'results.jsonl').open('a') as f:f.write(json.dumps(r,sort_keys=True)+'\n')
 print(r['status'],r['module'],r.get('objectSHA256',''),flush=True)
def validate():
 for m,z in sizeReceipt.items():
  assert sha(resolve(m))==z['objectSHA256']
  for i,pin in z['directImportObjects'].items(): assert sha(resolve(i))==pin,(i,resolve(i))
 for m,pin in rootCarryReceipt['directImportObjects'].items(): assert sha(resolve(m))==pin,(m,resolve(m))
 for m,pin in rootEqReceipt['directImportObjects'].items(): assert sha(resolve(m))==pin,(m,resolve(m))
 for r in sizePlan['records']:
  for m,pin in r['baselineDirectObjects'].items(): assert sha(resolve(m))==pin,(m,resolve(m))
 for m,(obj,rec) in extraPins.items():
  assert resolve(m)==extras/(m+'.olean') and sha(resolve(m))==obj and sha(extras/(m+'.receipt.json'))==rec
 for m,pin in wideReceipt['directImportObjects'].items():
  assert sha(resolve(m))==pin,(m,resolve(m))
 for m,(obj,rec) in priorPins.items():
  assert resolve(m)==prior/(m+'.olean') and sha(resolve(m))==obj and sha(prior/(m+'.receipt.json'))==rec
 for m,pin in plan['externalObjectPins'].items():
  actual=resolve(m);assert actual is not None and actual==rest/pin['object'] and sha(actual)==pin['sha256'],(m,actual)
 assert sha(base.parent/'source-pins.json')==plan['baselineSourcePinSHA256']
for m,h in expected.items():assert sha(sourcePaths[m])==h
try:
 validate(); print('OUT',out,flush=True)
 for m,h in expected.items():
  p=sourcePaths[m];imports=re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
  missing=[i for i in imports if resolve(i) is None]
  if missing:event(dict(module=m,status='BLOCKED',missing=missing));continue
  assert resolve(m) is None
  imp={i:sha(resolve(i)) for i in imports};src=out/(m+'.lean');shutil.copy2(p,src);assert sha(src)==h
  log=out/(m+'.log');tmp=out/(m+'.candidate.olean');obj=out/(m+'.olean')
  print('RUN',m,h,flush=True);t=time.monotonic()
  with log.open('xb') as f:
   try:rc=subprocess.run([str(rest/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(tmp),str(src)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200).returncode
   except subprocess.TimeoutExpired:rc=124
  assert sha(p)==h and sha(src)==h and imp=={i:sha(resolve(i)) for i in imports}
  if rc or failure.search(log.read_text()) or not tmp.is_file() or not tmp.stat().st_size:
   event(dict(module=m,status='FAILED',exit=rc,sourceSHA256=h,logSHA256=sha(log)));print(log.read_text()[-2000:],flush=True);continue
  tmp.rename(obj);obj.chmod(0o444);rec=out/(m+'.receipt.json')
  rec.write_text(json.dumps(dict(module=m,sourceSHA256=h,objectSHA256=sha(obj),logSHA256=sha(log),exit=0,directImportObjects=imp,baselineSourcePinSHA256=plan['baselineSourcePinSHA256'],priorFinalReceiptSHA256=priorPins['ActualOldNativeOwnerLiteralT0HeldWeakMismatchDefect432'][1],wallSeconds=time.monotonic()-t),indent=2,sort_keys=True)+'\n')
  event(dict(module=m,status='STRICT_PASS',objectSHA256=sha(obj),receiptSHA256=sha(rec)))
 validate()
finally:
 lease.unlink(missing_ok=True)
