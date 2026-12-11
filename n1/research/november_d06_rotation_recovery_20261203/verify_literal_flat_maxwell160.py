"""Exact local curl gauge reduction and continuum angular tensor fixture."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from pathlib import Path
from hashlib import sha1
import sys

roots=[Path(x) for x in sys.argv[1:]]
pins={'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
      'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'angular_band153.md':'34f10ebeb6d1f4913c6a9076b62a0f976b66a844',
      'selector_ward159.md':'85100fe317ab4ef948bba5b2b429d0692c968a26'}
def blob(p):
    b=p.read_bytes()
    return sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
for n,s in pins.items(): assert any((d/n).exists() and blob(d/n)==s for d in roots),n
def step(x,i,n=1): return tuple(v+(n if j==i else 0) for j,v in enumerate(x))
r=Random(160); edge=0
for l in (2,3,6):
    grid=list(product(range(l),repeat=4))
    A={(x,i):r.randint(-90,90) for x in grid for i in range(4) if x[i]+1<l}
    def tree(x):
        y=(0,0,0,0); V=0
        for i,n in enumerate(x):
            for _ in range(n):
                V+=A[y,i]
                y=step(y,i)
        return V
    def plaquette(x,j,i):
        return A[x,j]+A[step(x,j),i]-A[step(x,i),j]-A[x,i]
    for (x,i),val in A.items():
        y=x
        rhs=0
        for j in reversed(range(i+1,4)):
            for _ in range(x[j]):
                y=step(y,j,-1)
                rhs+=plaquette(y,j,i)
        assert tree(x)+val-tree(step(x,i))==rhs
        edge+=1

ps=list(combinations(range(4),2))
T=0
for m in (1,2,3,4,5):
    for v in product(range(-m,m+1),repeat=4):
        norm=sum(t*t for t in v)
        if not norm: continue
        # Dimensionless r^4 Hess Γ/(1/(4π²)).
        H=[[F(8*v[i]*v[j],norm)-(2 if i==j else 0)
            for j in range(4)] for i in range(4)]
        P=[[-((H[i][k] if j==l else 0)-(H[i][l] if j==k else 0)
                -(H[j][k] if i==l else 0)+(H[j][l] if i==k else 0))
            for k,l in ps] for i,j in ps]
        assert sum(z*z for row in P for z in row)==96
        T+=1
assert 2*3*4**2*F(96,4**2)==576
assert -2+8*F(1,5)+4*(1+F(1,5))==F(22,5)
print(len(pins),"source pins;",edge,"exact rooted faces/edge reductions;",T,
      "direction-recognizing tensor fixtures; Wick prefactor and H4 powers exact.")
