from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import json,re,hashlib,subprocess,os,time,threading
out=Path(__file__).resolve().parent;r=out.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
planfile=out/'plan.json';pin=sha(planfile);p=json.loads(planfile.read_text())
paths=[out]+[r/x for x in p['paths']];env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
mods={x['module']:x for x in p['modules']};done={};failed={};mutex=threading.Lock()
def resolve(m):
 rel=Path(*m.split('.')).with_suffix('.olean');return next((d/rel for d in paths if (d/rel).is_file() and (d/rel).stat().st_size),None)
def event(e):
 with mutex:
  with (out/'results.jsonl').open('a') as f:f.write(json.dumps(e,sort_keys=True)+'\n')
  print(e['status'],e['module'],e.get('objectSHA256',''),flush=True)
def run(m):
 spec=mods[m];src=out/(m+'.lean');assert sha(src)==spec['sourceSHA256'] and sha(r/spec['oldSource'])==spec['oldSourceSHA256']
 assert re.findall(r'^import\s+(\S+)',src.read_text(),re.M)==spec['imports']
 ips={i:sha(resolve(i)) for i in spec['imports']}
 for i in spec['imports']:
  if i in mods:assert resolve(i)==out/(i+'.olean') and ips[i]==done[i],(m,i,resolve(i))
  else:assert ips[i]==spec['fixed'][i],(m,i)
 log=src.with_suffix('.log');tmp=src.with_suffix('.candidate.olean');obj=src.with_suffix('.olean')
 print('RUN',m,spec['sourceSHA256'],flush=True);t=time.monotonic()
 with log.open('xb') as f:
  try:rc=subprocess.run([str(r/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(tmp),str(src)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600).returncode
  except subprocess.TimeoutExpired:rc=124
 assert sha(src)==spec['sourceSHA256'] and pin==sha(planfile) and ips=={i:sha(resolve(i)) for i in spec['imports']}
 e=dict(module=m,exit=rc,sourceSHA256=sha(src),logSHA256=sha(log),directImportObjects=ips,planSHA256=pin,wallSeconds=time.monotonic()-t)
 if rc or not tmp.is_file() or not tmp.stat().st_size or re.search(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses.*sorry',log.read_text(),re.I):
  e['status']='FAILED';event(e);return None
 tmp.rename(obj);obj.chmod(0o444);e['status']='STRICT_PASS';e['objectSHA256']=sha(obj);src.with_suffix('.receipt.json').write_text(json.dumps(e,indent=2,sort_keys=True)+'\n');event(e);return e['objectSHA256']
with ThreadPoolExecutor(max_workers=3) as pool:
 pending=set(mods);running={}
 while pending or running:
  for m in list(pending):
   if any(i in failed for i in mods[m]['imports']):
    pending.remove(m);failed[m]=True;event(dict(module=m,status='BLOCKED'));continue
   if len(running)<3 and all(i not in mods or i in done for i in mods[m]['imports']):
    pending.remove(m);running[pool.submit(run,m)]=m
  if not running:
   if pending:raise RuntimeError(('cycle',pending))
   break
  fs,_=wait(running,return_when=FIRST_COMPLETED)
  for f in fs:
   m=running.pop(f)
   try:x=f.result()
   except Exception as e:event(dict(module=m,status='EXCEPTION',error=repr(e)));x=None
   if x:done[m]=x
   else:failed[m]=True
print('DONE',len(done),'failed',len(failed),flush=True)
