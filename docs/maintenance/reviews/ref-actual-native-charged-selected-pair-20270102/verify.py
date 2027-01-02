import random
from itertools import product
import sympy as s
rng=random.Random(1639)
checks=0
for b in [False,True]:
 for _ in range(5):
  mats=[s.Matrix(4,3,lambda i,j:rng.randint(-3,3)+s.I*rng.randint(-2,2)) for _ in range(4)]
  if b:mats=[M.conjugate() for M in mats]
  K0=s.Matrix(4,4,lambda i,j:rng.randint(-2,2)+s.I*rng.randint(-2,2));K=K0-K0.T
  clean=lambda X:X.applyfunc(s.expand)
  zero=s.zeros(4,3)
  for mask in range(16):
   J=[i for i in range(4) if mask&(1<<i)];R=[i for i in range(4) if i not in J]
   a=sum([mats[i] for i in J],zero);r=sum([mats[i] for i in R],zero);A=sum(mats,zero)
   v=clean(a.T*K*a)
   assert v==clean(sum([mats[i].T*K*mats[j] for i,j in product(J,J)],s.zeros(3)))
   assert v.T==-v
   assert clean(A.T*K*A-v-r.T*K*a-A.T*K*r)==s.zeros(3)
   pairs=[(i,j) for i,j in product(R,J)]+[(i,j) for i,j in product(range(4),R)]
   assert len(pairs)==len(set(pairs))==16-len(J)**2;checks+=1
for _ in range(100):
 u=[rng.randint(-5,5) for _ in range(4)];v=[rng.randint(-5,5) for _ in range(4)]
 w=[rng.randint(1,5) for _ in range(4)]
 assert sum((w[i]+w[j])*abs(u[i]*v[j]) for i,j in product(range(4),repeat=2))==sum(w[i]*abs(u[i]) for i in range(4))*sum(map(abs,v))+sum(map(abs,u))*sum(w[i]*abs(v[i]) for i in range(4))
 checks+=1
print('PASS',checks,'exact selected same-side congruences, omission telescopes and rooted product identities')
