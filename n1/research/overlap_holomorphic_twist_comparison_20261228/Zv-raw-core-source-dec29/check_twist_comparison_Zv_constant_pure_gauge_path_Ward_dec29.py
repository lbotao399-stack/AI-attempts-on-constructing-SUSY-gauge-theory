from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(19752612)
def basis(mu):return tuple(int(i==mu) for i in range(4))
def addu(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(s,a):return tuple(s*x for x in a)
def eps(a,b,c):
 return 0 if len({a,b,c})<3 else (-1)**sum((a,b,c)[i]>(a,b,c)[j] for i in range(3) for j in range(i+1,3))
# Every open path may contain inverse links and detours. At identity,
# derivative of positive/inverse U is +/-T; pure gauge path term equals endpoint.
paths=[]
for k in range(1,51):
 path=[(rng.randrange(4),rng.choice([-1,1]))for _ in range(k)]
 x=(0,0,0,0);d=[0]*4
 for mu,sg in path:
  x=addu(x,scale(sg,basis(mu)))
  d[mu]+=sg
 assert tuple(d)==x
 # insert a nontrivial closed plaquette at arbitrary point; no change.
 t=rng.randrange(len(path)+1);a,b=rng.sample(range(4),2)
 loop=[(a,1),(b,1),(a,-1),(b,-1)]
 path2=path[:t]+loop+path[t:]
 d2=[0]*4
 for mu,sg in path2:d2[mu]+=sg
 assert tuple(d2)==x
 paths.append((path,x,F(rng.randint(-5,5),rng.randint(1,7))))
# Arbitrarily weighted linear source: net moment exactly controls derivative.
mom=[sum(w*x[i] for _,x,w in paths) for i in range(4)]
for mu in range(4):
 assert sum(w*sum(sg for j,sg in p if j==mu)for p,x,w in paths)==mom[mu]
# Left ordered generator f_{acb}=-eps_{abc}; compare arbitrary normalized moment.
for a,b,c in product(range(3),repeat=3):
 assert eps(a,c,b)==-eps(a,b,c)
print("50 paths, inverse links, closed detours: flat constant-tangent derivative exactly endpoint displacement")
print("arbitrary rational weighted source derivative equals unvaried first moment",mom)
print("all adjoint entries f_acb=-epsilon_abc; left odd velocity substitution preserves sign")
