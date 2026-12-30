from pathlib import Path
import os,sys,subprocess,time,hashlib,json,shutil
here=Path(__file__).resolve().parent
proj=(here/'../../step16-prep/owner/project').resolve()
local=here/'lib'; ml=proj/'.lake/packages/mathlib'; mllib=ml/'.lake/build/lib/lean'; plib=proj/'.lake/build/lib/lean'
local.mkdir(exist_ok=True)
os.environ["LEAN_PATH"] = str(local)+":"+os.environ.get("LEAN_PATH", "")
seen=set(); order=[]
# Reuse only already compiled dependencies in the shared exact project or this lane.
def source(m):
 rel=Path(m.replace('.','/')+'.lean')
 for d in (here/'replay-src',proj,ml):
  f=d/rel
  if f.exists():return d,f
 raise FileNotFoundError(m)
def visit(m):
 if m in seen:return
 seen.add(m)
 rel=Path(m.replace('.','/')+'.olean')
 if any((d/rel).exists() for d in (local,plib,mllib)):return
 root,f=source(m)
 for line in f.read_text().splitlines():
  s=line.strip()
  for pre in ('public import ','public meta import ','private import ','meta import ','import '):
   if s.startswith(pre):
    for sub in s[len(pre):].split():
     if sub.startswith('--'):break
     visit(sub)
    break
 order.append((m,root,f))
visit(sys.argv[1] if len(sys.argv)>1 else 'Paper.Bilinear')
print('BUILD',len(order),'selected missing modules',flush=True)
(here/'build-plan.json').write_text(json.dumps([{'module':m,'source':str(f),'sha256':hashlib.sha256(f.read_bytes()).hexdigest()} for m,root,f in order],indent=2))
for i,(m,root,f) in enumerate(order,1):
 if shutil.disk_usage(here).free < 850*1024*1024:
  print("STOP: free disk below 850 MiB safety margin",flush=True);sys.exit(2)
 out=local/Path(m.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
 log=here/'logs'/f'{m}.log'
 print(f'[{i}/{len(order)}] {m}',flush=True)
 start=time.monotonic()
 with log.open('w') as stream:
  opts=['-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true'] if m.startswith('Mathlib.') else []
  ret=subprocess.run(['lean']+opts+['-R',str(root),'-o',str(out),str(f)],cwd=proj,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
 print(f'[{i}/{len(order)}] exit={ret.returncode} time={time.monotonic()-start:.1f}s',flush=True)
 if ret.returncode: print(log.read_text()[-5000:],flush=True);sys.exit(ret.returncode)
print('ALL SELECTED MODULES EXIT0',flush=True)
