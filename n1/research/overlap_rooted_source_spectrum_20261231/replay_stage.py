#!/usr/bin/env python3
"""Fresh replay using caller-provided, pinned prior source/Mathlib LEAN_PATH.
Pass a new --output directory; existing outputs are never overwritten.
Set LEAN_BIN or put Lean 4.32.0 on PATH. No network or package autoupdate.
The aggregate audit can be run directly against prebuilt exact modules as well.
"""
from pathlib import Path
import argparse,json,os,re,shutil,subprocess,sys
r=Path(__file__).resolve().parent
a=argparse.ArgumentParser()
a.add_argument('--output',type=Path)
a.add_argument('--dry-run',action='store_true')
p=a.parse_args()
mods={}
for f in sorted(r.rglob('*.lean')):
    if f.name.startswith('Audit') or f.name in ('Cells.original.lean','AggregateAudit.lean'):continue
    m=('XuGap.' if f.parent.name=='XuGap' else '')+f.stem
    assert m not in mods,m
    mods[m]=f
assert len(mods)==70
deps={m:set(re.findall(r'^import (\S+)',f.read_text(),re.M))&mods.keys() for m,f in mods.items()}
order=[]
while len(order)<len(mods):
    todo=[m for m in sorted(mods) if m not in order and deps[m]<=set(order)]
    assert todo, 'nontrivial cycle'
    order.extend(todo)
if p.dry_run:
    print('\n'.join(order));sys.exit(0)
if p.output is None:a.error('--output is required for replay')
out=p.output.resolve();out.mkdir(parents=True,exist_ok=False)
s=out/'src'; s.mkdir(); lib=out/'lib';lib.mkdir();logs=out/'logs';logs.mkdir()
lean=os.environ.get('LEAN_BIN','lean')
version=subprocess.check_output([lean,'--version'],text=True)
assert '4.32.0' in version,version
assert os.environ.get('LEAN_PATH'),'Set pinned dependency LEAN_PATH first.'
env=dict(os.environ,LEAN_PATH=str(lib)+os.pathsep+os.environ['LEAN_PATH'])
flags=[lean,'-j1','--trust=0','-DwarningAsError=true']
for m in order:
    path=Path(*m.split('.'))
    x=s/path.with_suffix('.lean');x.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(mods[m],x)
    y=lib/path.with_suffix('.olean');y.parent.mkdir(parents=True,exist_ok=True)
    with (logs/(m+'.log')).open('w') as log:subprocess.run([*flags,'-R',str(s),'-o',str(y),str(x)],env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    print('EXIT0:',m,flush=True)
with (logs/'aggregate-audit.log').open('w') as log:subprocess.run([*flags,str(r/'AggregateAudit.lean')],env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
t=(logs/'aggregate-audit.log').read_text()
names=set(re.findall(r"'([^']+)' does not depend on any axioms",t))
for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",t):
    assert set(map(str.strip,ax.split(',')))<={'propext','Classical.choice','Quot.sound'},(n,ax)
    names.add(n)
expected=set(re.findall(r'^#print axioms (\S+)',(r/'AggregateAudit.lean').read_text(),re.M))
assert names==expected and len(names)==473 and 'error:' not in t and 'sorryAx' not in t
print('PASS: fresh stage replay and aggregate 473 distinct standard-only/axiom-free reports.')
