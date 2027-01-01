from pathlib import Path
import os,csv,hashlib,shutil,subprocess,re,concurrent.futures as cf
r=Path(__file__).resolve().parent;out=r/'packet22-CanonicalCopiedAAndWeakDQ-clean';out.mkdir(exist_ok=True);logs=out/'logs';logs.mkdir(exist_ok=True)
rows={x['module']:x for x in csv.DictReader((r/'actual-CanonicalCopiedAAndWeakDQ-native-closure.tsv').open(),delimiter='\t')}
prior=[r/'packet21-SelectedPhysicalFloorFromIdentityRows-clean',r/'packet20-CanonicalCovarianceFromMixedRows-clean',r/'packet20-CanonicalUsedHeldGaussianSectorMassFromGram-clean',r/'packet19-ScheduledSixCarryCanonicalUniformUsedHeld-clean',r/'packet18-ScheduledSixCarryCanonicalHeld-clean',r/'packet17-ScheduledSixCarryUnaffectedRawQ-clean',r/'packet11-ScheduledSixCarryAllAnchors-clean',r/'packet11-ScheduledSixCarry-clean',r/'packet10-MeasuredGramE1-clean']
done=set();deps={};files={}
for n,a in rows.items():
 src=r/a['logical_source'];data=src.read_bytes();assert hashlib.sha256(data).hexdigest()==a['source_sha256'],n
 dst=out/(n.replace('.','/')+'.lean');dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(data);files[n]=dst;ds=set()
 for line in data.decode().splitlines():
  m=re.match(r'^\s*(?:public\s+|meta\s+)?import\s+(.*)$',line)
  if m:
   for x in m[1].split():
    if x.startswith('--'):break
    if x in rows:ds.add(x)
 deps[n]=ds
while True:
 ready=[n for n in rows if n not in done and deps[n]<=done]
 oldnum=len(done)
 for n in ready:
  rel=Path(n.replace('.','/')+'.lean')
  for p in prior:
   src=p/rel;obj=src.with_suffix('.olean');log=p/'logs'/(n+'.log')
   if src.exists() and obj.exists() and log.exists() and src.read_bytes()==files[n].read_bytes() and b'sorryAx' not in log.read_bytes() and b'error:' not in log.read_bytes():
    shutil.copy2(obj,files[n].with_suffix('.olean'));shutil.copy2(log,logs/(n+'.log'));done.add(n);break
 if len(done)==oldnum:break
print('REUSED exact clean physical dependency sources',len(done),'new',len(rows)-len(done),flush=True)
libs=[r/'mathlib/.lake/build/lib/lean',*sorted((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean'))];env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,[out,*libs]));env['PATH']=str(r/'toolchain/bin')+os.pathsep+env['PATH'];lean=r/'toolchain/bin/lean';pending=set(rows)-done;running={}
def comp(n):
 f=files[n];x=subprocess.run([str(lean),'-j1','--trust=0','-o',str(f.with_suffix('.olean').relative_to(out)),str(f.relative_to(out))],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(logs/(n+'.log')).write_bytes(x.stdout)
 if x.returncode or b'sorryAx' in x.stdout:raise RuntimeError(n+'\n'+x.stdout.decode(errors='replace')[-3000:])
 return n
with cf.ThreadPoolExecutor(max_workers=2) as pool:
 while pending or running:
  for n in sorted(pending):
   if len(running)>=2:break
   if deps[n]<=done:pending.remove(n);running[pool.submit(comp,n)]=n
  if not running:raise RuntimeError('cyclic '+str(pending))
  fin,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for f in fin:
   n=running.pop(f);f.result();done.add(n);print('PASS',len(done),n,flush=True)
for root in ('ActualOldNativeAllChannelCanonicalIdentityFloor432','ActualOldNativeAllChannelDQCanonicalRadius432','ActualOldNativeSameBorelSelectedDQWeak432'):
 check=subprocess.run(['leanchecker','-v',root],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (logs/(root+'.kernel.log')).write_bytes(check.stdout)
 assert check.returncode==0 and ('replaying '+root).encode() in check.stdout
 print('PASS exact clean actual root',root,len(done),flush=True)
