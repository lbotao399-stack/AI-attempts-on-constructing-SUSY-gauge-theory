from fractions import Fraction as F
from collections import deque
N=18; O=(0,0,0)
def adj(x):
 for j in range(3):
  for s in (1,-1):
   y=list(x); y[j]=(y[j]+s)%N; y=tuple(y)
   if y!=O:yield y
star=list(adj(O));src=star[0];out=[];allE=set()
for dst in star[1:]:
 used=set(); lens=[]; interiors=set()
 for k in range(4):
  todo=deque([src]); parent={src:None}
  while todo and dst not in parent:
   x=todo.popleft()
   for y in sorted(adj(x)):
    if y not in parent and tuple(sorted((x,y))) not in used:
     parent[y]=x;todo.append(y)
  assert dst in parent
  x=dst; l=0
  while parent[x] is not None:
   if x not in (src,dst): assert x not in interiors; interiors.add(x)
   y=parent[x]; e=tuple(sorted((x,y)));used.add(e);allE.add(e);x=y;l+=1
  lens.append(l)
 out.append(lens)
assert max(map(max,out))==6
bad=((8,8,8),(9,8,8)); assert bad not in allE
t=1-F(1,2**20); p=(1-t**6)/(1+t**6); assert p<F(1,2**17)
assert F(11,4)**2<8
eps=F(5,2**20)
rho0=864*100*8*F(1,10**7)
rhop=6*102*4*F(1,10**6)
L=F(15,16)**2*(1-rho0)*(1-rhop)
U=1/((1-rho0)*(1-rhop))
assert L>F(4,5) and U<F(11,10)
D=F(1,4)*U/L/(1-eps)/(1-F(32,10**6))
ans=3-D
assert ans>F(265,100)
print(dict(native_path_lengths=out,bad_bond=bad,disagree_bound=float(eps),charged_ratio_lower=float(ans),
    distinct_star_vectors=True,exact_bad_cycles=4))
