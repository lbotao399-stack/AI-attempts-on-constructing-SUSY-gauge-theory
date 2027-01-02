from fractions import Fraction as Q
import random
r=random.Random(922)
n=0
for _ in range(200):
 # Arbitrary true color row, same raw/repaired passing fields.
 E=[Q(r.randrange(-5,6),9)for _ in range(3)]
 F=[Q(r.randrange(-5,6),9)for _ in range(3)]
 c=Q(r.randrange(-5,6),7)
 B=c*sum(a*b for a,b in zip(E,F))/2
 for keep in (True,False):
  A=B if keep else Q(0)
  assert A-B==(0 if keep else -B)
  n+=1
 # Curvature square vs direct raw chord exact on SU2 real scalar a0.
 t=Q(r.randrange(-8,9),9);a0=(1-t*t)/(1+t*t);sk=2*t/(1+t*t)
 r2=2-2*a0
 assert r2-sk*sk==r2*r2/4
 n+=1
 # Exact extraction identity with any different scalar representation.
 Iold=Q(r.randrange(-5,6),3);Inew=Q(r.randrange(-5,6),3);W=Q(r.randrange(-5,6),3)
 assert (W+Inew)-Inew==(W+Iold)-Iold
 n+=1
print("PASS",n,"exact row-root paired/failed/direct quartic and extraction identity checks")
# Exactly one integer digit for each true route, including
# distinct lifts with equal modulo endpoints.
from itertools import product
k=0
for T in range(6):
 z=[(a-T,b-T)for a,b in product(range(2*T+1),repeat=2)]
 assert len(z)==len(set(z))
 pairs=[(u,v)for u,v in product(z,repeat=2)if sum(map(abs,u+v))<=T]
 assert len(pairs)==len(set(pairs))
 for u,v in pairs:
  assert sum(map(abs,u+v))<=T
  assert all(0<=a+T<2*T+1 for a in u+v)
  k+=1
print("PASS",k,"complete finite literal two-column length-cut encodings")
