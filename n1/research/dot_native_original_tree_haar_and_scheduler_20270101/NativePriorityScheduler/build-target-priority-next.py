#!/usr/bin/env python3
"""Pinned native target scheduler. Dry-run unless explicitly started after ALL old builders drain.
No source regeneration, no object/log overwrite, actual Lean trust0, one module per worker.
Touch --pause-file to drain current children and stop launching new ones.
"""
from pathlib import Path
import argparse,atexit,collections,concurrent.futures as cf,hashlib,heapq,json,os,re,signal,stat,subprocess,sys,time
root=Path(__file__).resolve().parent; rest=root.parent; src=root/'project'; parent=root/'objects'; logs=root/'logs'
PIN='9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672'
SOURCE_PINS_SHA='80501a6d58ddecb6387f577ab23bc1c9adeb28f6453e6d7788b02297014759e5'
PARSER=argparse.ArgumentParser(description=__doc__)
PARSER.add_argument('--workers',type=int,default=2)
PARSER.add_argument('--execute-after-all-builders-paused',action='store_true')
PARSER.add_argument('--stamp',default=time.strftime('%Y%m%d-%H%M%S',time.gmtime()))
PARSER.add_argument('--pause-file',type=Path,default=root/'PAUSE_NATIVE_PRIORITY_PARENT')
PARSER.add_argument('--source-pins',type=Path,default=rest/'author-lane/native-priority-all-graph-source-pins.tsv')
PARSER.add_argument('--quarantine-stale-after-pause',action='store_true',help='preserve stale object/log/receipt in separate directory, never overwrite')
args=PARSER.parse_args()
if args.workers<1:raise SystemExit('workers must be positive')
if not re.fullmatch(r'[A-Za-z0-9_.-]+',args.stamp):raise SystemExit('bad stamp')
if args.quarantine_stale_after_pause and not args.execute_after_all_builders_paused:raise SystemExit('quarantine requires execute and drained old builders')

def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for x in iter(lambda:f.read(1<<20),b''):h.update(x)
 return h.hexdigest()
def lex(p):return os.path.lexists(p)
def regular(p,nonempty=False):
 try:
  st=p.lstat();return stat.S_ISREG(st.st_mode) and (not nonempty or st.st_size>0)
 except OSError:return False
stop=False
def request_pause(signum,frame):
 global stop
 stop=True
# Set before acquiring an execution lease so SIGUSR1 during the scan is only a drain request.
if args.execute_after_all_builders_paused:signal.signal(signal.SIGUSR1,request_pause)
stamp=args.stamp
lease=root/'native-priority-parent.lock'; run_dir=root/'priority-staging'/stamp; quarantine=root/'priority-quarantine'/stamp; result_path=root/('target-priority-result-'+stamp+'.json')
lease_token=f'{os.getpid()} {stamp}\n'.encode()
def release_lease():
 if regular(lease,True) and lease.read_bytes()==lease_token:lease.unlink()
# Execute scan is performed only under this lease, before source/history/reuse/stale checks.
# It cannot control legacy producers; explicit all-builders-drained and no toolchain/source/cache mutation are hard external preconditions.
if args.execute_after_all_builders_paused:
 if stop or lex(args.pause_file):raise SystemExit('pause already requested; no launch')
 try:fd=os.open(lease,os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600)
 except FileExistsError:raise SystemExit('scheduler lease exists; verify prior builder before manual removal')
 try:os.write(fd,lease_token)
 finally:os.close(fd)
 atexit.register(release_lease)
 if any(lex(x) for x in (run_dir,quarantine,result_path)):raise SystemExit('stamp staging/quarantine/result already exists; no moves made')
TOOL_PINS={
 'toolchain/bin/lean':'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550',
 'toolchain/lib/lean/libInit_shared.so':'2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5',
 'toolchain/lib/lean/libleanshared.so':'52c37024db38569f7e8911cfbc6819a2d97d0a8c336e74c3da8590e2cc1e099b',
 'toolchain/lib/lean/libleanshared_1.so':'2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5',
 'toolchain/lib/lean/libleanshared_2.so':'2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5',
 'mathlib/lake-manifest.json':'015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd',
 'author-port/project/lake-manifest.json':'357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826'}
def toolpins_ok():
 return all(regular(rest/p,True) and sha(rest/p)==h for p,h in TOOL_PINS.items()) and subprocess.check_output(['git','-C',str(rest/'mathlib'),'rev-parse','HEAD'],text=True).strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
if not toolpins_ok():raise SystemExit('Lean toolchain or Mathlib manifest/commit pin moved')
def toolstat():return {p:((rest/p).stat().st_ino,(rest/p).stat().st_size,(rest/p).stat().st_mtime_ns) for p in TOOL_PINS}
initial_toolstat=toolstat()
G=root/'target-graph.json'
if sha(G)!=PIN:raise SystemExit('PINNED GRAPH SHA MOVED; refuse to regenerate or run')
g=json.loads(G.read_text()); sources={m:src/(m.replace('.','/')+'.lean') for m in g}
paths={m:Path(m.replace('.','/')+'.olean') for m in g}
rev=collections.defaultdict(set)
for m,ds in g.items():
 for d in ds:
  if d not in g:raise SystemExit('missing graph dep '+d)
  rev[d].add(m)
# Exact full graph local source pins frozen separately (YM provenance crosswalk plus non-YM local source hashes).
if sha(args.source_pins)!=SOURCE_PINS_SHA:raise SystemExit('full source pin manifest SHA moved')
pins={}
for l in args.source_pins.read_text().splitlines()[1:]:
 m,d=l.split('\t');pins[m]=d
if set(pins)!=set(g):raise SystemExit('full source pin coverage mismatch')
for m,p in sources.items():
 if not regular(p,True) or sha(p)!=pins[m]:raise SystemExit('source pin moved: '+m)
# Topological order once; source graph is immutable and need not be re-extracted.
indeg={m:len(ds) for m,ds in g.items()}; q=[m for m,n in indeg.items() if n==0];heapq.heapify(q);topo=[]
while q:
 m=heapq.heappop(q);topo.append(m)
 for x in rev[m]:
  indeg[x]-=1
  if indeg[x]==0:heapq.heappush(q,x)
if len(topo)!=len(g):raise SystemExit('graph has a cycle')
# All exact prior PASS logs, including active old log on read-only dry-run. No log is renamed here.
history=set()
for f in sorted(root.glob('target-build*.log')):
 if not regular(f):raise SystemExit('non-regular historical PASS log '+str(f))
 for l in f.read_text(errors='replace').splitlines():
  if re.match(r'^PASS \d+ ',l):history.add(l.split()[-1])

# Earlier separately verified Startup Ink/Clock exact 16-module receipt was copied
# into parent with original mtimes, but its log was not a target-build PASS ledger.
# Reuse it only from exact frozen manifest + exact strict build log + local hashes;
# still require recursive graph closure and historical dependency freshness below.
hist_manifest=rest/'author-lane/packet28-author-native-startup-ink-manifest.txt'
historical_extra=set()
if lex(hist_manifest):
 if not regular(hist_manifest,True):raise SystemExit('non-regular Startup receipt manifest')
 if sha(hist_manifest)!='5f5b00c23238786d6c9c7227933ed67daea2e9d0d3dffeaaa4997ceb1ef4054d':raise SystemExit('old Startup native receipt manifest changed')
 entries={l.split()[1]:l.split()[0] for l in hist_manifest.read_text().splitlines() if re.match(r'^[0-9a-f]{64}  ',l)}
 strict=set()
 for fn in ('startup-ink-build.log','startup-clock-build.log'):
  if sha(root/fn)!=entries[fn]:raise SystemExit('old Startup strict build log changed')
  strict.update(l.split()[-1] for l in (root/fn).read_text().splitlines() if l.startswith('STRICT PASS '))
 for m in strict&set(g):
  pp='project/'+str(paths[m].with_suffix('.lean'));oo='objects-startup/'+str(paths[m]);ll='logs-startup/'+m+'.log'
  o=parent/paths[m];l=logs/(m+'.log')
  if pp in entries and oo in entries and ll in entries and regular(o,True) and regular(l) and pins[m]==entries[pp] and sha(o)==entries[oo] and sha(l)==entries[ll]:historical_extra.add(m)
 history.update(historical_extra)

def badlog(p):
 b=p.read_bytes()
 return re.search(rb"\berror(?:\([^)]*\))?:|\bunsolved goals?\b|\bsorryAx\b|\b(?:declaration\s+)?uses\s+[`'\"]?sorry\b",b,re.IGNORECASE) is not None

def paths_for(m):return parent/paths[m],logs/(m+'.log'),logs/(m+'.priority.receipt.json'),logs/(m+'.independent.receipt.json')
def receipt_ok(m,o,l,r):
 try:
  if not regular(r,True):return False
  a=json.loads(r.read_text())
  if r.name==m+'.priority.receipt.json':
   if a.get('graphSHA256')!=PIN:return False
  elif r.name==m+'.independent.receipt.json':
   # Explicitly recognized old independent receipt schema had no graph SHA.
   if 'graphSHA256' in a and a['graphSHA256']!=PIN:return False
  else:return False
  return a['source']==str(sources[m].relative_to(src)) and a['module']==m and a['exit']==0 and a['sourceSHA256']==pins[m] and a['objectSHA256']==sha(o) and a['logSHA256']==sha(l) and set(a['directImportObjects'])==set(g[m]) and all(sha(parent/paths[d])==a['directImportObjects'][d] for d in g[m])
 except (OSError,KeyError,ValueError):return False
known=set(); reasons=collections.Counter(); stale={}
for m in topo:
 o,l,r,ind=paths_for(m)
 reason=None
 if m not in history:reason='no historical PASS'
 elif not (regular(o,True) and regular(l)):reason='missing/nonregular/empty object or nonregular log'
 elif o.stat().st_mtime_ns < sources[m].stat().st_mtime_ns:reason='source newer than object'
 elif badlog(l):reason='bad historical log'
 elif not set(g[m])<=known:reason='dependency closure not reusable'
 elif lex(r) or lex(ind):
  if not all(receipt_ok(m,o,l,x) for x in (r,ind) if lex(x)):reason='exact dependency receipt mismatch'
 elif any((parent/paths[d]).stat().st_mtime_ns>o.stat().st_mtime_ns for d in g[m]):reason='historical dependency newer than object (no exact hash receipt)'
 if reason:
  reasons[reason]+=1
  if any(lex(p) for p in (o,l,r,ind)):stale[m]=(reason,[p for p in (o,l,r,ind) if lex(p)])
 else:known.add(m)
initial=set(known);pending=set(g)-known
old_targets=['Paper.Target','Paper.TargetTests','YM.CF.Matter.Rep','Paper.Step03','Paper.Step04','Paper.Step06','Paper.Step07','Paper.Step11','Paper.Step24','YM.CF.Scree.Brief','Paper.Step08','Paper.Step09','Paper.Step10','Paper.Step12','Paper.Step13']
priority_targets=['YM.CF.Vale.Archer','YM.CF.Vp929.Stage.API','YM.CF.Vp929.Budget.Correction','YM.CF.Vp929.Fixed.Delivery','Paper.Step13','Paper.Step08','Paper.Step09','Paper.Step10','Paper.Step12','Paper.Step24','YM.CF.Scree.Brief']+old_targets
priority={}
def addprio(m,rank):
 if priority.get(m,999)<=rank:return
 priority[m]=rank
 for d in g[m]:addprio(d,rank)
for i,m in enumerate(priority_targets):addprio(m,i)
if set(priority)!=set(g):raise SystemExit('priority target coverage mismatch')
# Longest same-priority downstream chain through pending graph and immediate unlock count.
height={};unlock={}
for m in reversed(topo):
 if m in pending:
  nxt=[x for x in rev[m] if x in pending and priority[x]==priority[m]]
  height[m]=1+max((height[x] for x in nxt),default=0);unlock[m]=len(nxt)
def key(m):return (priority[m],-height[m],-unlock[m],m)
ready=sorted((m for m in pending if set(g[m])<=known),key=key)
print('PIN',PIN,'nodes',len(g),'workers',args.workers,'historical PASS names',len(history),'prior exact Startup manifest',len(historical_extra),'reusable recursively',len(known),'pending',len(pending),'ready',len(ready),flush=True)
print('REUSE REASONS',dict(reasons),'stale artifact groups',len(stale),flush=True)
print('NEXT',[(m,key(m)) for m in ready[:15]],flush=True)
for m,(reason,ps) in list(stale.items())[:15]:print('STALE',m,reason,[str(p.relative_to(root)) for p in ps],flush=True)
if not args.execute_after_all_builders_paused:
 print('DRY RUN; no parent files written; exact old compiler outputs and sync receipt operations untouched',flush=True);sys.exit(0)
# Execute scan was already under exclusive lease. External legacy producers must remain drained.
if stop or lex(args.pause_file):raise SystemExit('pause requested during scan; no launch')
failed={};running={};new=[]
try:
 if stale and not args.quarantine_stale_after_pause:raise SystemExit('stale parent files found; rerun dry-run and explicitly authorize preservation before rebuild')
 # Reserve unique paths before any old artifacts are moved; reject dangling links too.
 if stop or lex(args.pause_file):raise SystemExit('pause before staging; no moves')
 if any(lex(x) for x in (run_dir,quarantine,result_path)):raise SystemExit('stamp paths appeared; no moves')
 if stale:
  for _,ps in stale.values():
   for p in ps:
    if not (regular(p) or p.is_symlink()):raise SystemExit('unknown stale artifact type, no moves: '+str(p))
 run_dir.mkdir(parents=True,exist_ok=False)
 if stale:
  quarantine.mkdir(parents=True,exist_ok=False)
  for m,(reason,ps) in stale.items():
   for p in ps:
    dest=quarantine/p.relative_to(root);dest.parent.mkdir(parents=True,exist_ok=True)
    if lex(dest):raise SystemExit('quarantine destination exists: '+str(dest))
    # Exclusive hardlink, including dangling symlink itself, then unlink old name; preserve exact artifact without replacement.
    os.link(p,dest,follow_symlinks=False);p.unlink()
   print('QUARANTINED',m,reason,flush=True)
 libs=[rest/'mathlib/.lake/build/lib/lean',*sorted((rest/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean'))]
 env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,[parent,*libs]));env['PATH']=str(rest/'toolchain/bin')+os.pathsep+env['PATH'];env['LEAN_NUM_THREADS']='1';lean=rest/'toolchain/bin/lean'
 # Precondition known dependencies are immutable parent artifacts. Install new outputs only after exact success.
 def native(m):
  p=sources[m];o,l,rec,ind=paths_for(m);tmp=run_dir/paths[m];tmp.parent.mkdir(parents=True,exist_ok=True);log=run_dir/'logs'/(m+'.log');log.parent.mkdir(parents=True,exist_ok=True)
  if any(lex(x) for x in (o,l,rec,ind)):return False,'overlap before native'
  if toolstat()!=initial_toolstat:return False,'toolchain stat moved'
  if not all(regular(parent/paths[d],True) for d in g[m]):return False,'direct object not regular/nonempty'
  h=sha(p);dep={d:sha(parent/paths[d]) for d in g[m]}
  if h!=pins[m]:return False,'source pin moved'
  with log.open('xb') as f:res=subprocess.run([str(lean),'-j1','--trust=0','-o',str(tmp),str(p.relative_to(src))],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
  if res.returncode or badlog(log) or not regular(tmp,True):return False,f'Lean exit {res.returncode}; staged log {log}'
  if toolstat()!=initial_toolstat or sha(p)!=h or {d:sha(parent/paths[d]) for d in g[m]}!=dep:return False,'source/direct dependency/toolchain stat moved'
  a={'module':m,'source':str(p.relative_to(src)),'sourceSHA256':h,'directImportObjects':dep,'objectSHA256':sha(tmp),'logSHA256':sha(log),'exit':0,'graphSHA256':PIN}
  a_bytes=json.dumps(a,sort_keys=True,indent=2).encode()
  # All writes exclusive, no overwriting existing parent files. A failed partial install is preserved and quarantined on next approved resume.
  o.parent.mkdir(parents=True,exist_ok=True);l.parent.mkdir(parents=True,exist_ok=True)
  try:
   with rec.open('xb') as f:f.write(a_bytes)
   rec.chmod(0o444)
   # Both hardlink names share read-only inode. No old producer may edit either name.
   tmp.chmod(0o444);log.chmod(0o444)
   os.link(tmp,o)  # exclusive same-filesystem install; no duplicate object bytes
   os.link(log,l)
  except FileExistsError:return False,'overlap during exclusive install; preserve partial and stop'
  if not regular(o,True) or not regular(l) or sha(o)!=a['objectSHA256'] or sha(l)!=a['logSHA256']:return False,'post-install digest mismatch'
  return True,sha(rec)
 with cf.ThreadPoolExecutor(max_workers=args.workers) as pool:
  while pending or running:
   if lex(args.pause_file):stop=True
   if not stop and not failed:
    for m in sorted(pending,key=key):
     if len(running)>=args.workers:break
     if stop or lex(args.pause_file):stop=True;break
     if set(g[m])<=known:
      pending.remove(m);running[pool.submit(native,m)]=m;print('RUN',m,key(m),flush=True)
   if not running:break
   fin,_=cf.wait(running,timeout=2,return_when=cf.FIRST_COMPLETED)
   for f in fin:
    m=running.pop(f)
    try:ok,msg=f.result()
    except Exception as e:ok,msg=False,repr(e)
    if ok:known.add(m);new.append(m);print('RECEIPT',m,msg,flush=True);print('PASS',len(known),m,flush=True)
    else:failed[m]=msg;print('FAIL',m,msg,flush=True);stop=True
   # A pause never cancels submitted native jobs; no new jobs are submitted after stop.
 result={'graphSHA256':PIN,'initialReusable':sorted(initial),'newStrict':new,'remaining':sorted(pending),'failed':failed,'paused':stop,'childrenDrained':not running}
 if not toolpins_ok():failed['toolchain']='end-of-run toolchain/Mathlib pin moved';result['failed']=failed
 result_path.open('x').write(json.dumps(result,indent=2,sort_keys=True))
 print('SUMMARY',len(known),'new',len(new),'failed',len(failed),'pending',len(pending),'paused',stop,'native children drained',not running,flush=True)
finally:
 release_lease()
if failed or (pending and not stop):sys.exit(1)
