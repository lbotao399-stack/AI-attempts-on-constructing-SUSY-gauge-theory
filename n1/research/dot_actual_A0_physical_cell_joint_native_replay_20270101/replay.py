#!/usr/bin/env python3
"""Replay precisely the 69-source physical A0 restriction/common-lift chain.
Requires pinned Lean v4.32.0 and Mathlib commit 81a5d257 with its pinned
packages built. Provide their library search paths via --lean-path.
Use a fresh output directory; no upstream .olean from another variant is used.
"""
import argparse,csv,hashlib,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--lean',type=Path,required=True);p.add_argument('--lean-path',required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
root=Path(__file__).resolve().parent;repo=a.repo.resolve();out=a.out.resolve();lean=a.lean.resolve();out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()): raise SystemExit('Output directory must be empty')
assert 'version 4.32.0' in subprocess.check_output([str(lean),'--version'],text=True)
rows=list(csv.DictReader((root/'DEPENDENCIES.tsv').open(),delimiter='\t'));assert len(rows)==69
for row in rows:
 src=(root/'Native'/row['source'][4:]) if row['source'].startswith('NEW/') else (repo/row['source']); b=src.read_bytes(); assert hashlib.sha256(b).hexdigest()==row['sha256'],row['source']; target=out/(row['module'].replace('.','/')+'.lean');target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
env=os.environ.copy();env['LEAN_PATH']=str(out)+':'+a.lean_path
for i,row in enumerate(rows,1):
 target=Path(row['module'].replace('.','/')+'.lean'); log=out/(row['module']+'.log')
 with log.open('wb') as f:subprocess.run([str(lean),'--trust=0','-o',str(target.with_suffix('.olean')),str(target)],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 z=log.read_text(errors='replace');assert 'sorryAx' not in z and 'declaration uses `sorry`' not in z and 'error:' not in z,log;print('PASS',i,row['module'],flush=True)
(out/'Audit.lean').write_bytes((root/'Audit.lean').read_bytes());r=subprocess.run([str(lean),'--trust=0','Audit.lean'],cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
(out/'JOINT.log').write_text(r.stdout);assert 'sorryAx' not in r.stdout and r.stdout.count('Quot.sound')==3 and r.stdout.count('Classical.choice')==3 and r.stdout.count('propext')==3;print(r.stdout,end='')
