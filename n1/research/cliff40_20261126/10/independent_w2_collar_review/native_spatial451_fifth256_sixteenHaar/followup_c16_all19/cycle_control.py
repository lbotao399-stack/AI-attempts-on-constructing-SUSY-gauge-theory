from fractions import Fraction as Q
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
p=Path('native48_orbit_shell_fifth_topo.json');d=json.loads(p.read_text())
V=[tuple(x) for x in d['physically_marked_component_vertices']]
C=[V.index(tuple(x)) for x in d['native_8_cycle_core']]
C=C[7:]+C[:7]  # only physical cycle mark is now on final edge

g=[0]*20;u=[[] for _ in V];pair={};tag=[];stars={};deg=[0]*20
for t in d['actual_20_direct_spokes']:g[V.index(tuple(t['o']))]+=t['sign']
for f in d['actual_74_factors']:
 a={V.index(tuple(x)) for x in f['selected_odd']}; x=tuple(f['even']);w=Counter()
 for s in f['all_true_spokes']:
  v=tuple(s['site']);w[V.index(v) if v in V else -1]+=s['sign']
 assert a==set(w)-{-1};h=w[-1]
 if len(a)==1:
  o=next(iter(a));u[o].append((h,w[o]));deg[o]+=24
 elif len(a)==2:
  i,j=sorted(a);assert w[i]==w[j]==1;pair[i,j]=h
  M=[(s["site"],s["sign"],s["phase"]) for s in f["all_true_spokes"] if s["phase"]]
  if M:tag.append((x,i,j,M))
 else:
  z=next(v for v in a if v in C);leaves=sorted(a-{z})
  assert all(w[v]==1 for v in a)
  stars[x]=(h,z,leaves)
assert tag==[((4,5,6,5),*sorted((C[-1],C[0])),[([4,5,5,5],1,-1)])]
# degree of radial primitive ell=0 in each incident variable at most 68
deg=[x+48 for x in deg]
for _,z,ls in stars.values():
 for v in [z]+ls:deg[v]+=68
for v in C:deg[v]+=48
n=8+(max(max(deg),252)+2)//2
# Exact Chebyshev U nodes without executing any unrelated script body.
ns={};exec(Path('native48_orbit_shell_twocolor_nodes.py').read_text().split('with open("native48_orbit_shell_twocolor_nodes.txt"')[0],ns)
with open('native48_orbit_shell_fifth_cycle_input_control.txt','w') as f:
 print(n,file=f)
 for r in ns['cheb'](n):
  w=tuple(Q(2,n+1)*(1-z) for z in ns['sq'](r)[::-1]);print(ns['emit'](r),ns['emit'](w),file=f)
 for a in range(20):
  print(g[a],len(u[a]),*(v for b in u[a] for v in b),file=f)
 print(len(stars),file=f)
 for h,z,ls in stars.values():print(h,z,*ls,file=f)
 print(*C,file=f)
 print(*(pair[tuple(sorted((a,b)))] for a,b in zip(C,C[1:]+C[:1])),file=f)
print(json.dumps(dict(source=sha256(p.read_bytes()).hexdigest(),direct_h=g,unary_pairs=u,stars=list(stars.values()),core=C,cycle_h=[pair[tuple(sorted((a,b)))] for a,b in zip(C,C[1:]+C[:1])],degrees=deg,radial_n=n)))
