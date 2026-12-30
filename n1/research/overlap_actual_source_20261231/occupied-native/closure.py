from pathlib import Path
import subprocess,re,json
here=Path(__file__).resolve().parent; repo=(here/'../../candidate').resolve()
main='79291abedfb9487f0611b92140a3ba7b2ec7365b'
tree=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',main],text=True).splitlines()
# historical exact 4.19 source directories; exclude later native ports and derived slices.
hist=[p for p in tree if p.endswith('.lean') and re.search(r'n1/research/mass_gap_u0[12]_[^/]+_20261228/',p)]
by={}
for p in hist: by.setdefault(Path(p).stem,[]).append(p)
cache={}
def src(p):
 if p not in cache:cache[p]=subprocess.check_output(['git','-C',str(repo),'show',f'{main}:{p}'],text=True)
 return cache[p]
def locate(mod):
 n=mod.split('.')[-1]
 if mod in ['XuGap.ActualFiniteSU2OverlapU01','XuGap.ActualSU2HaarU01','XuGap.ActualU1GaugeAdmissionU01']:
  return next(p for p in by[n] if '/mass_gap_u01_' in p)
 ps=by.get(n,[])
 if len(ps)!=1: raise ValueError((mod,ps))
 return ps[0]
def closure(start):
 seen=set(); order=[]; missing=[]; mathlib=set(); edges={}
 def visit(m):
  if m.startswith('Mathlib'):mathlib.add(m);return
  if m in seen:return
  seen.add(m)
  try:p=locate(m)
  except ValueError as e:missing.append((m,str(e)));return
  s=src(p)
  deps=[x for ln in s.splitlines() if ln.startswith('import ') for x in ln[len('import '):].split() if not x.startswith('--')]
  edges[m]=deps
  for d in deps:visit(d)
  b=subprocess.check_output(['git','-C',str(repo),'rev-parse',f'{main}:{p}'],text=True).strip()
  order.append({'module':m,'path':p,'blob':b,'lines':len(s.splitlines()),'imports':deps})
 visit(start)
 return {'start':start,'modules':order,'missing':missing,'mathlib':sorted(mathlib),'lines':sum(r['lines'] for r in order)}
out=[closure(s) for s in ['XuGap.OccupiedCharacteristic','XuGap.ActualU2NativeRawOccupiedIdentity']]
(here/'closure.json').write_text(json.dumps(out,indent=2))
for o in out:
 print(o['start'],len(o['modules']),'modules',o['lines'],'lines',len(o['mathlib']),'Mathlib direct',len(o['missing']),'missing')
 print('missing:',o['missing'])
 print('first',[(r['module'],r['lines']) for r in o['modules'][:20]])
