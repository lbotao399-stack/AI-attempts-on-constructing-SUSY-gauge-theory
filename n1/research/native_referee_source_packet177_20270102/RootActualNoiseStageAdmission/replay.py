from pathlib import Path
import hashlib,json,re,subprocess,os,time,shutil
out=Path(__file__).resolve().parent;rest=out.parent;lane=rest/'author-presum-lane/mixed-jets-native';D=lane/'owner-priority10-geometry-drafts';base=rest/'author-presum-lane/canonical-physical-native-runs/Jan01-1859-physical-priority10/objects'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
planpath=out/'plan.json'
assert sha(planpath)=='d78e4a162584c7648d7a19120a1ea5822a3cedb069d72bc864fbbd2885f3c55c'
plan=json.loads(planpath.read_text());assert not plan['missing'];assert sha(base.parent/'source-pins.json')==plan['baselineSourcePinSHA256']=='ad031d950970762504b19233c9f6df901ba8225315a20abd6940158c05d20fc4'
strictRoot=rest/'root-annular-primary-priority10'
rootrec=json.loads((strictRoot/'ActualOldNativeLocalReadRestrictionCore432.receipt.json').read_text())
assert rootrec['exit']==0 and rootrec['objectSHA256']==sha(strictRoot/'ActualOldNativeLocalReadRestrictionCore432.olean')
paths=[out]+[rest/x for x in plan['paths']]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
failure=re.compile(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses\s+[`\'"]?sorry\b',re.I)
def resolve(m):
 q=Path(*m.split('.')).with_suffix('.olean')
 return next((d/q for d in paths if (d/q).is_file() and (d/q).stat().st_size),None)
def event(r):
 with (out/'results.jsonl').open('a') as f:f.write(json.dumps(r,sort_keys=True)+'\n')
 print(r['status'],r['module'],r.get('objectSHA256',''),flush=True)
def validate():
 for m,h in rootrec['directImportObjects'].items(): assert sha(resolve(m))==h,(m,resolve(m))
 for m,p in plan['externalObjectPins'].items():
  actual=resolve(m);assert actual==rest/p['object'] and sha(actual)==p['sha256'],(m,actual,p)
 assert sha(planpath)=='d78e4a162584c7648d7a19120a1ea5822a3cedb069d72bc864fbbd2885f3c55c'
 assert sha(base.parent/'source-pins.json')==plan['baselineSourcePinSHA256']
validate()
lease=out/'replay.lease';fd=os.open(lease,os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o444);os.write(fd,str(out).encode());os.close(fd)
try:
 for p in plan['sourceModules']:
  m=p['module'];source=(lane if p['sourceRoot']=='lane' else rest)/p['source'];h=p['sha256'];assert sha(source)==h
  imports=re.findall(r'^import\s+(\S+)',source.read_text(),re.M);assert imports==p['imports']
  missing=[i for i in imports if resolve(i) is None]
  if missing:event(dict(module=m,status='BLOCKED',missing=missing));continue
  if resolve(m):
   event(dict(module=m,status='EXISTING_COLLISION',path=str(resolve(m))));continue
  imp={i:sha(resolve(i)) for i in imports};src=out/(m+'.lean');assert source==src and sha(src)==h
  log=out/(m+'.log');tmp=out/(m+'.candidate.olean');obj=out/(m+'.olean')
  print('RUN',m,h,flush=True);t=time.monotonic()
  with log.open('xb') as f:
   try:rc=subprocess.run([str(rest/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(tmp),str(src)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600).returncode
   except subprocess.TimeoutExpired:rc=124
  assert sha(source)==h and sha(src)==h and imp=={i:sha(resolve(i)) for i in imports}
  if rc or failure.search(log.read_text()) or not tmp.is_file() or not tmp.stat().st_size:
   event(dict(module=m,status='FAILED',exit=rc,sourceSHA256=h,logSHA256=sha(log)));print(log.read_text()[-2000:],flush=True);continue
  tmp.rename(obj);obj.chmod(0o444);rec=out/(m+'.receipt.json')
  rec.write_text(json.dumps(dict(module=m,sourceSHA256=h,objectSHA256=sha(obj),logSHA256=sha(log),exit=0,directImportObjects=imp,baselineSourcePinSHA256=plan['baselineSourcePinSHA256'],planSHA256=sha(planpath),wallSeconds=time.monotonic()-t),indent=2,sort_keys=True)+'\n')
  event(dict(module=m,status='STRICT_PASS',objectSHA256=sha(obj),receiptSHA256=sha(rec)))
 validate()
finally:
 lease.unlink(missing_ok=True)
