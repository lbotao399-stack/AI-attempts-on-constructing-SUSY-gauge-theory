from pathlib import Path
import hashlib,json,subprocess,os,re,time,shutil
out=Path(__file__).resolve().parent;rest=out.parent
lane=rest/'author-presum-lane/mixed-jets-native'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
plan=lane/'actual-mixed-canonical-original43-plan.json'
assert sha(plan)=='160aa2356809e208fe97d27799d707a83776ddc4af0a5f7acf91ef36c3361872'
records=json.loads(plan.read_text());assert len(records)==43
by={r['module']:r for r in records};assert len(by)==43
base=[rest/p for p in ['step05-lane/rebound-ell','author-lane','step05-lane/imports','cold2-lane/imports','u13-weak-independent','b1-resume/delta-donor','packet20-CanonicalUsedHeldGaussianSectorMassFromGram-clean','packet19-ScheduledSixCarryCanonicalHeldSectorAndC3-clean','packet11-ScheduledSixCarryAllAnchors-clean','dag','ell-dag']]
# Exact authoritative old Step05 paths, including precise prior canonical held object directory.
base[7]=rest/'packet19-ScheduledSixCarryCanonicalUniformUsedHeld-clean'
paths=[out,lane/'objects-step05-canonical-original-base',*base,rest/'mathlib/.lake/build/lib/lean',*sorted((rest/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')),rest/'toolchain/lib/lean']
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,paths));env['LEAN_NUM_THREADS']='1'
def resolve(m):
 q=Path(*m.split('.')).with_suffix('.olean')
 return next((d/q for d in paths if (d/q).is_file() and (d/q).stat().st_size>0),None)
extfile=lane/'canonical-original43-external-pins.json'
reusefile=lane/'canonical-original43-reuse-pins.json'
assert sha(extfile)=='7cae65efaea9f98ff7e4eb968c9eec30a606f2deac021f6770a4e4f7b29e418a'
assert sha(reusefile)=='4f73be99b91ea1bf40da5f69eb45e28a531823c4182eeb1116cbc3bbdaa5a367'
external=json.loads(extfile.read_text());reuse=json.loads(reusefile.read_text())
for d,v in external.items():
 p=resolve(d);assert p is not None and sha(p)==v['sha256'],(d,p,v)
for r in reuse:
 m=r['module'];p=resolve(m);assert p is not None and sha(p)==r['objectSHA256'],(m,p,r)
 for d,h in r['directImportObjects'].items():
  q=resolve(d);assert q is not None and sha(q)==h,(m,d,q,h)
ancestryfile=out/'external-ancestry.json'
assert sha(ancestryfile)=='9b9eba449bc636a4dbf0283101fca8793198cb8aef02f5c77e8a6e845568911f'
ancestry=json.loads(ancestryfile.read_text())
assert not ancestry['missing'] and not ancestry['hazards']
def check_ancestry():
 for m,row in ancestry['result'].items():
  p=resolve(m)
  assert p is not None and p==rest/row['object'] and sha(p)==row['objectSHA256'],(m,p)
  if 'source' in row:assert sha(rest/row['source'])==row['sourceSHA256'],m
check_ancestry()
def imports(p):return re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
def append(r):
 with (out/'results.jsonl').open('a') as f:f.write(json.dumps(r,sort_keys=True)+'\n')
 print(r['status'],r['module'],r.get('objectSHA256',''),flush=True)
bad=re.compile(r'error(?:\([^)]*\))?:|declaration uses\s+[`\'"]?sorry\b|sorryAx|unsolved goals',re.I)
done=set()
for r in records:
 src=lane/r['source'];assert sha(src)==r['sha256']
 dst=out/(r['module']+'.lean')
 if dst.exists():assert sha(dst)==r['sha256']
 else:shutil.copy2(src,dst)
for r in records:
 if (out/'PAUSE_AFTER_CURRENT').exists():
  print('PAUSED BETWEEN MODULES',len(done),flush=True);break
 m=r['module'];p=out/(m+'.lean');assert sha(p)==r['sha256']
 ds=imports(p);missing=[d for d in ds if (d in by and d not in done) or resolve(d) is None]
 if missing:append({'module':m,'status':'BLOCKED','missing':missing,'sourceSHA256':r['sha256']});continue
 d={x:sha(resolve(x)) for x in ds}
 for x,h in d.items():
  if x in external:assert h==external[x]['sha256'],(x,h)
 o=out/(m+'.olean');log=out/(m+'.log');receipt=out/(m+'.receipt.json')
 if o.exists() and log.exists() and receipt.exists():
  rr=json.loads(receipt.read_text())
  if rr.get('sourceSHA256')==sha(p) and rr.get('objectSHA256')==sha(o) and rr.get('logSHA256')==sha(log) and rr.get('directImportObjects')==d and rr.get('exit')==0 and not bad.search(log.read_text()):
   done.add(m);append({'module':m,'status':'REUSE','objectSHA256':sha(o)});continue
 if o.exists() or receipt.exists():append({'module':m,'status':'STALE_DO_NOT_OVERWRITE'});continue
 if log.exists():log.rename(out/(m+'.prior-'+sha(log)[:12]+'.log'))
 start=time.monotonic();print('RUN',m,r['sha256'],flush=True)
 with log.open('xb') as f:
  try:code=subprocess.run([str(rest/'toolchain/bin/lean'),'-j1','--trust=0','-o',str(o),str(p)],stdout=f,stderr=subprocess.STDOUT,env=env,cwd=out,timeout=900).returncode
  except subprocess.TimeoutExpired:code=124
 assert sha(p)==r['sha256'] and d=={x:sha(resolve(x)) for x in ds}
 if code or not o.is_file() or not o.stat().st_size or bad.search(log.read_text()):
  append({'module':m,'status':'FAILED','exit':code,'sourceSHA256':r['sha256'],'logSHA256':sha(log)});print(log.read_text()[-2000:],flush=True);continue
 o.chmod(0o444)
 rr={'module':m,'coherentPlanSHA256':sha(plan),'externalPinManifestSHA256':sha(extfile),'externalAncestrySHA256':sha(ancestryfile),'reusePinManifestSHA256':sha(reusefile),'sourceSHA256':sha(p),'objectSHA256':sha(o),'logSHA256':sha(log),'directImportObjects':d,'exit':0,'wallSeconds':time.monotonic()-start}
 receipt.write_text(json.dumps(rr,indent=2,sort_keys=True)+'\n')
 done.add(m);append({'module':m,'status':'STRICT_PASS','objectSHA256':sha(o),'receiptSHA256':sha(receipt)})
check_ancestry()
print('DONE',len(done),'of',len(records),flush=True)
