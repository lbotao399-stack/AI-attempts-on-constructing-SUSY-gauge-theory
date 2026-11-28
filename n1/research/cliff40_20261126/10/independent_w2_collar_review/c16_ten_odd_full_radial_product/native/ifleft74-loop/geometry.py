from pathlib import Path
import sys,json,itertools
sys.path.insert(0,str(Path.cwd()))
exec(Path('ifleft74-bridge/geometry.py').read_text().split('J=dict')[0])
C={f:set(nb(f))&A for f in Y}
def score(c):
 V=T2|set(c); Pa=[(f,sorted(s&V)) for f,s in C.items() if len(s&V)>1]
 E=[(q,r) for q,r in pure if {q,r}<=V]
 D={q:set() for q in V}
 for f,a in Pa:
  for q in a:D[q]|=set(a)-{q}
 for q,r in E:D[q].add(r);D[r].add(q)
 cc=[]
 for q in V:
  if any(q in s for s in cc):continue
  s={q}; w=[q]
  for k in w:
   for y in D[k]-s:s.add(y);w.append(y)
  cc.append(s)
 return len(E)+sum(len(a)-1 for f,a in Pa)-len(V)+len(cc),Pa,E,cc
base=score(())
for h in range(1,4):
 out=[]
 for c in itertools.combinations(sorted(L-T2),h):
  s=score(c)
  if s[0]>base[0] and any(p1 in r and set(c)<=r for r in s[3]):out.append((c,s))
 if out:
  print('found rank',h,'total',len(out), 'first', [(q,a[:3]) for q,a in out[:7]])
  break
assert h==3 and len(out)==2
a,b,c=(7,3,4,5),(7,2,5,5),(7,3,6,5)
v1=y1; y=y2
v_e=[(v1,a),(a,b),(b,c),(c,y)]
f_e=[(6,3,4,5),(7,2,4,5),(7,2,6,5),(6,3,6,5)]
C0=(b,a,c);D=score(C0);V=T2|set(C0)
assert D[0]==1 and not D[2] and (C0 in [x[0] for x in out])
assert all(set(C[f])&V==set(q) and mm([co(f,z) for z in set(nb(f))-set(q)])==[6,0,0] and all(co(f,z)==(1,0) for z in q) for f,q in zip(f_e,v_e))
p={}
for q in (a,b,c):
 profiles=[mm([co(f,z) for z in set(nb(f))-{q}]) for f in Y if set(C[f])&V=={q}]
 exp=mm([co(q,r) for r in nb(q) if tuple(sorted((q,r))) in pure])
 assert sorted(profiles)==[[7,0,0]]*(4 if q==a else 3) and exp==[2 if q==a else 3,0,0]
 p[str(q)]={'F7':4 if q==a else 3,'exp':exp[0]}
E_support={e for e in pure if set(e)&V}
Y_support={f for f in Y if C[f]&V}
assert len(L-(V-P))==66
count=8*len(Y_support)+len(E_support)
marks=[(f,q,co(f,q)[1]) for f in Y_support for q in nb(f) if co(f,q)[1]]
assert len(marks)==5
Z=dict(topology='left74 restricted 8 odd true loop, 66 left held, all four original pins',minimum_added_odds=h,minimum_candidate_count=len(out),added=sorted(C0),cycle=[p1,z,(5,2,6,3),x2,y,a,b,c,v1,p1],right_graph_not_used=True,true_close_path={'vertices':[v1,a,b,c,y],'four_even_nodes':f_e,'profiles':p},thermal_uniform_raw_bound=count,retained_left_marks=sorted(marks),all_native_nonunaries=D[1])
Z['cycle']=[p1,z,(5,2,6,3),x2,y,c,b,a,v1,p1]
Path('ifleft74-loop/geometry.json').write_text(json.dumps(Z,indent=2)+'\n')
print('exact live thermal incidence bound:',count,'even',len(Y_support),'primitive',len(E_support))
