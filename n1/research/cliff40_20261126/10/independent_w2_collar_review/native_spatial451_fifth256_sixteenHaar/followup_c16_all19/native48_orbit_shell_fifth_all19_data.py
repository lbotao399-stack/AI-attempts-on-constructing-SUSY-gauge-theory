from fractions import Fraction as Q
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
p=Path('native48_orbit_shell_fifth_topo.json');d=json.loads(p.read_text())
V=[tuple(x) for x in d['physically_marked_component_vertices']]
C=[V.index(tuple(x)) for x in d['native_8_cycle_core']];C=C[7:]+C[:7]
g=[[] for _ in V];u=[[] for _ in V];pair={};tag=[];stars={};phase=[0]*20;marks=0
for t in d['actual_20_direct_spokes']:
 g[V.index(tuple(t['o']))].append((t['sign'],t['phase']));marks+=t['phase']!=0
def moment(a):return [sum(s*p**j for s,p in a) for j in range(3)]
for f in d['actual_74_factors']:
 a={V.index(tuple(x)) for x in f['selected_odd']};x=tuple(f['even']);w={};fixed=[]
 for s in f['all_true_spokes']:
  v=tuple(s['site']);t=(s['sign'],s['phase']);marks+=s['phase']!=0
  if v in V:w[V.index(v)]=t
  else:fixed.append(t)
 assert a==set(w);h,d1,d2=moment(fixed)
 if len(a)==1:
  o=next(iter(a));b,q=w[o];u[o].append((h,d1,d2,b,q))
 elif len(a)==2:
  i,j=sorted(a);assert w[i]==w[j]==(1,0);pair[i,j]=h
  if d1 or d2:tag.append((x,i,j,d1,d2))
 else:
  z=next(v for v in a if v in C);ls=sorted(a-{z})
  assert all(w[v][0]==1 for v in a) and w[z]==(1,0) and d1==d2==0
  # Original even primitive x dot R(p) q. Absorb R(p) into q'=R(p)q.
  for v in ls:phase[v]=-w[v][1]
  stars[x]=(h,z,ls)
assert marks==19 and tag==[((4,5,6,5),*sorted((C[-1],C[0])),-1,1)] and sum(t!=0 for t in phase)==1
G=[moment([(s,p-phase[v]) for s,p in gs]) for v,gs in enumerate(g)]
U=[[ (h,d1-(q+phase[v])*h,d2-2*(q+phase[v])*d1+(q+phase[v])**2*h,b) for h,d1,d2,b,q in fs] for v,fs in enumerate(u)]
# Bond0 radial degree=48+20; Bond1=48+21. With source use ±1 for vector parity.
# 145 nodes exact to 289 > all possible local degrees (<=260).
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 145
assert n>=145
ns={};exec(Path('native48_orbit_shell_twocolor_nodes.py').read_text().split('with open("native48_orbit_shell_twocolor_nodes.txt"')[0],ns)
name='native48_orbit_shell_fifth_all19_input'+('_'+str(n) if n!=145 else '')+'.txt'
with open(name,'w') as f:
 print(n,file=f)
 for r in ns['cheb'](n):
  w=tuple(Q(2,n+1)*(1-z) for z in ns['sq'](r)[::-1]);print(ns['emit'](r),ns['emit'](w),file=f)
 for a in range(20):
  print(*G[a],len(U[a]),*(v for b in U[a] for v in b),file=f)
 print(len(stars),file=f)
 for h,z,ls in stars.values():print(h,z,*ls,file=f)
 print(*C,file=f)
 print(*(pair[tuple(sorted((a,b)))] for a,b in zip(C,C[1:]+C[:1])),file=f)
 print(tag[0][-2],tag[0][-1],file=f)
print(json.dumps(dict(source=sha256(p.read_bytes()).hexdigest(),radial_n=n,direct=G,unaries=U,rephase=phase,stars=list(stars.values()),core=C,source_marks=marks,edge_tag=tag)))
