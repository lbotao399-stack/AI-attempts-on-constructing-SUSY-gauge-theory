from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from itertools import product
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_rational_gram_api import times,div
import json
B=Path(__file__).parent
p=json.loads((B/'native48_joint_class_witness.json').read_text())
eta={tuple(v):s for v,s in p['common_pinned_exterior']}
x=(4,4,4,4);a=(5,4,5,4);b=(3,5,4,4);S={x,a,b}
X={q:set(neighbors(q)) for q in S}
assert not X[a]&X[b] and len(X[a]&X[x])==len(X[b]&X[x])==2
Y=set().union(*X.values()); assert len(Y)==20
sig=lambda u,v:(lambda e:qsign(e[:4],e[4],0,1))(edge(u,v)[0])
cut=[]
for o in sorted(Y):
 N=set(neighbors(o)); inc=sorted((v,sig(o,v)) for v in N&S)
 ext=sorted((v,sig(o,v),eta.get(v,1)) for v in N-S)
 cut.append(dict(odd=o,inc=inc,ext=ext,h=sum(s*t for v,s,t in ext)))
def F(g,N=22):
 h=Q(g,4)
 y=sum(h**n/(factorial(n)*factorial(n+1)) for n in range(N+1))
 tail=h**(N+1)/(factorial(N+1)*factorial(N+2))/(1-h/((N+2)*(N+3)))
 return y,y+tail
def rect(z,P,Q0):
 shared=[q for q in cut if len(q['inc'])==2 and z in dict(q['inc'])]
 assert len(shared)==2 and all(q['h']==-2 for q in shared)
 def k(p,r):
  h=(Q(1),Q(1))
  for q in shared:
   d=dict(q['inc'])
   g=sum(((-2 if j==0 else 0)+d[x]*u+d[z]*v)**2 for j,(u,v) in enumerate(zip(p,r)))
   h=times(h,F(g))
  return h
 u,v=P;r,s=Q0
 w=div(times(k(u,r),k(v,s)),times(k(u,s),k(v,r)))
 assert not(w[0]<=1<=w[1])
 return [str(i) for i in w]
e0=(1,0,0,0);e1=(0,1,0,0);opp=lambda v:tuple(-q for q in v)
aa=rect(a,(e1,opp(e1)),(e1,opp(e1)))
bb=rect(b,(e0,e1),(e0,opp(e0)))
e=sum(Q(1,factorial(n)) for n in range(19))
e+=Q(2,factorial(19))
gamma=(e-1)/(e+1)
assert gamma**2<Q(214,1000)
print(json.dumps(dict(center=x,left=a,right=b,odd_factors=len(Y),full_cut=cut,
 adversarial_boundary_from_compatible_case=True,nontrivial_left_rectangular_odds=aa,
 nontrivial_right_rectangular_odds=bb,
 squared_sweep_TV_contraction_upper='107/500',one_step_channel_upper=str(gamma),
 no_global_mixing=True),indent=2))
