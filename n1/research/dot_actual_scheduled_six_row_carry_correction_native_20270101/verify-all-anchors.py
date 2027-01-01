"""Rebuild the exact actual same scheduled raw six-row physical correction from pinned source.

Requires Lean 4.32.0 (commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35)
and compiled Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
No old standalone duplicated module variants may be imported.
"""
from pathlib import Path
import argparse,csv,graphlib,hashlib,os,re,subprocess,concurrent.futures as cf
HERE=Path(__file__).resolve().parent
BASE='3096edebe4e55191ec8ccb6915bf2fd599d761af'
ROOT='ActualOldNativeScheduledRawSixCarryAllAnchors432'
LEANC='8c9756b28d64dab099da31a4c09229a9e6a2ef35'
MATHLIB='81a5d257c8e410db227a6665ed08f64fea08e997'
def digest(b):return hashlib.sha256(b).hexdigest()
def run(cmd,**kwargs):return subprocess.check_output(cmd,stderr=subprocess.STDOUT,**kwargs)
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--repo',required=True,type=Path)
 ap.add_argument('--mathlib',required=True,type=Path)
 ap.add_argument('--out',required=True,type=Path)
 ap.add_argument('--lean',default='lean')
 ap.add_argument('--jobs',type=int,default=4)
 ap.add_argument('--sources-only',action='store_true')
 ap.add_argument('--fresh',action='store_true')
 a=ap.parse_args(); repo=a.repo.resolve(); mathlib=a.mathlib.resolve();out=a.out.resolve()
 out.mkdir(parents=True,exist_ok=True)
 rows=list(csv.DictReader((HERE/'SOURCE-PINS.tsv').open(),delimiter='\t'))+list(csv.DictReader((HERE/'ALL-ANCHORS-EXTRA-PINS.tsv').open(),delimiter='\t'))
 names={x['module'] for x in rows}
 assert len(names)==len(rows) and ROOT in names
 files={}
 for row in rows:
  if row['origin']=='local': b=(HERE/row['path']).read_bytes()
  else: b=run(['git','-C',str(repo),'show',BASE+':'+row['path']])
  assert digest(b)==row['source_sha256'],row['module']
  dst=out/(row['module'].replace('.','/')+'.lean');dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(b)
  files[row['module']]=dst
 deps={}
 for n,src in files.items():
  direct=set()
  for l in src.read_text().splitlines():
   m=re.match(r'^\s*(?:public\s+|meta\s+)?import\s+(.*)$',l)
   if m:
    for x in m[1].split():
     if x.startswith('--'):break
     if x in names:direct.add(x)
  deps[n]=direct
 reachable=set()
 def visit(n):
  if n in reachable:return
  reachable.add(n)
  for child in deps[n]:visit(child)
 visit(ROOT);assert reachable==names,sorted(names-reachable)
 ts=graphlib.TopologicalSorter(deps);ts.prepare()
 print('source pins OK',len(rows),'modules')
 if a.sources_only:return
 ver=run([a.lean,'--version']).decode()
 assert LEANC[:12] in ver,ver
 assert run(['git','-C',str(mathlib),'rev-parse','HEAD']).decode().strip()==MATHLIB
 libs=[mathlib/'.lake/build/lib/lean',*sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'))]
 assert all(x.is_dir() for x in libs)
 env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,[out,*libs]))
 prefix=Path(run([a.lean,'--print-prefix']).decode().strip());env['PATH']=str(prefix/'bin')+os.pathsep+env.get('PATH','')
 logs=out/'logs';logs.mkdir(exist_ok=True)
 def compile_one(n):
  file=files[n];o=file.with_suffix('.olean')
  p=subprocess.run([a.lean,'--trust=0','-o',str(o.relative_to(out)),str(file.relative_to(out))],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  (logs/(n+'.log')).write_bytes(p.stdout)
  if p.returncode or b'sorryAx' in p.stdout:raise RuntimeError(n+'\n'+p.stdout.decode(errors='replace')[-2000:])
  assert o.is_file(),n
  return n
 running={};done=0
 with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  while ts.is_active():
   for n in ts.get_ready():running[pool.submit(compile_one,n)]=n
   fin,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
   for f in fin:
    n=running.pop(f);f.result();ts.done(n);done+=1
    print(done,n,flush=True)
 # Fresh independent kernel replay optional, local declaration replay always.
 check=['leanchecker','-v']+(['--fresh'] if a.fresh else [])+[ROOT]
 p=subprocess.run(check,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (logs/'kernel.log').write_bytes(p.stdout)
 assert p.returncode==0 and b'PANIC' not in p.stdout and ('replaying '+ROOT).encode() in p.stdout,p.stdout.decode(errors='replace')
 print('PASS',done,'exact project modules',ROOT,'fresh' if a.fresh else 'local')
if __name__=='__main__':main()
