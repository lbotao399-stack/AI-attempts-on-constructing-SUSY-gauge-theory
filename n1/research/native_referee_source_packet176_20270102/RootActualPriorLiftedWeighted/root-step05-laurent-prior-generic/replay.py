from pathlib import Path
import json,hashlib,re,shutil,os,subprocess,time
out=Path(__file__).resolve().parent;r=out.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=out/'plan.json';plan=json.loads(p.read_text());pin=sha(p)
paths=[out]+[r/x for x in plan['paths']]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
def resolve(i):
 rel=Path(*i.split('.')).with_suffix('.olean');return next((d/rel for d in paths if (d/rel).is_file() and (d/rel).stat().st_size),None)
def val():
 assert sha(p)==pin
 for m,v in plan['external'].items():assert resolve(m)==r/v['path'] and sha(resolve(m))==v['sha'],(m,resolve(m),v)
val()
def event(e):
 with (out/'results.jsonl').open('a') as f:f.write(json.dumps(e,sort_keys=True)+'\n')
 print(e['status'],e['module'],e.get('objectSHA256',''),flush=True)
for m,h in plan['sources'].items():
 src0=out/(m+'.lean');assert sha(src0)==h
 imp=re.findall(r'^import\s+(\S+)',src0.read_text(),re.M)
 missing=[i for i in imp if resolve(i) is None]
 if missing:event(dict(module=m,status='BLOCKED',missing=missing));continue
 assert resolve(m) is None
 imps={i:sha(resolve(i)) for i in imp}
 src=src0;assert sha(src)==h
 log=out/(m+'.log');obj=out/(m+'.olean');tmp=out/(m+'.candidate.olean')
 print('RUN',m,h,flush=True);t=time.monotonic()
 with log.open('xb') as f:
  try:rc=subprocess.run([str(r/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(tmp),str(src)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=420).returncode
  except subprocess.TimeoutExpired:rc=124
 assert sha(src)==h and sha(src0)==h and imps=={i:sha(resolve(i)) for i in imp}
 if rc or re.search(r'error(?:\([^)]*\))?:|sorryAx|unsolved goals|declaration uses.*sorry',log.read_text(),re.I) or not tmp.is_file() or not tmp.stat().st_size:
  event(dict(module=m,status='FAILED',exit=rc,sourceSHA256=h,logSHA256=sha(log)));print(log.read_text()[-2000:],flush=True);continue
 tmp.rename(obj);obj.chmod(0o444);rec=out/(m+'.receipt.json');rec.write_text(json.dumps(dict(module=m,sourceSHA256=h,objectSHA256=sha(obj),logSHA256=sha(log),exit=0,directImportObjects=imps,planSHA256=pin,wallSeconds=time.monotonic()-t),indent=2,sort_keys=True)+'\n')
 event(dict(module=m,status='STRICT_PASS',objectSHA256=sha(obj),receiptSHA256=sha(rec)))
val()
