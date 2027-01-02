from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(391)
N=7
zset=list(range(-2,3))
# Three arbitrary ell output rows, 2 physical plane inputs.
ell={(u,r,p):Q(rng.randrange(-5,6),7)for u,r,p in product(zset,range(3),range(2))}
B={(x,p):Q(rng.randrange(-5,6),3)for x,p in product(range(N),range(2))}
cd=Q(2,5)
A=sum(cd*B[x,p]**2/2 for x,p in B)+sum(sum(ell[u,r,p]*B[(x+u)%N,p]for u,p in product(zset,range(2)))**2/2 for x,r in product(range(N),range(3)))
H={}
for u,v,r,p,q in product(zset,zset,range(3),range(2),range(2)):
 H[v-u,p,q]=H.get((v-u,p,q),0)+ell[u,r,p]*ell[v,r,q]
for p in range(2):H[0,p,p]+=cd
J=sum(w*B[x,p]*B[(x+d)%N,q]/2 for (d,p,q),w in H.items()for x in range(N))
assert A==J
# Distinct integer displacements may have equal periodic endpoints; all retained.
assert (-4)%N==3%N and (-4,0,0) in H and (3,0,0) in H
# Coefficient signed label reanchor is exact even before sum: original x→x+u.
n=0
for x,u,v,r,p,q in product(range(N),zset,zset,range(3),range(2),range(2)):
 a=ell[u,r,p]*ell[v,r,q]*B[(x+u)%N,p]*B[(x+v)%N,q]
 xp=(x+u)%N; d=v-u
 b=ell[u,r,p]*ell[v,r,q]*B[xp,p]*B[(xp+d)%N,q]
 assert a==b;n+=1
print("PASS",n,"exact pair reanchor checks and full duplicate-lift energy equality")
