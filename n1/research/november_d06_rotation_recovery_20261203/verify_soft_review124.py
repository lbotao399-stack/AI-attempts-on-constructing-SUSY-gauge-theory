"""Independent finite combinatorial and projection gate controls."""
from itertools import product
from fractions import Fraction as F
from math import prod
import random
cnt=0
for N in [2,3,4]:
    V=list(product(range(N),repeat=2));n=len(V)
    for bits in range(1<<n):
        ds={(x,y):(bits>>(N*x+y))&1 for x,y in V}
        f=F(sum(ds.values()),n)
        e=sum(ds[x,y]!=ds[(x+1)%N,y] for x,y in V)+sum(ds[x,y]!=ds[x,(y+1)%N] for x,y in V)
        assert 2*f*(1-f)<=F(e,N)
        if F(1,4)<=f<=F(3,4): assert e>=F(3*N,8)
        cnt+=1
rng=random.Random(19);strip=0
for N in [3,4,5]:
  for _ in range(30):
    z={(x,y,k,a):rng.randrange(2) for x,y,k in product(range(N),repeat=3) for a in range(3)}
    def sh(v,a):
      w=list(v);w[a]=(w[a]+1)%N;return tuple(w)
    def dz(v,a,b):return z[(*v,a)]^z[(*sh(v,a),b)]^z[(*sh(v,b),a)]^z[(*v,b)]
    for a in range(3):
      others=[b for b in range(3) if b!=a]
      lines={}
      for Y in product(range(N),repeat=2):
        V=[0]*3
        for ax,y in zip(others,Y):V[ax]=y
        lines[Y]=sum(z[(*sh_n,a)] for sh_n in [tuple(V[i] if i!=a else t for i in range(3)) for t in range(N)])%2
        for j,b in enumerate(others):
          Y2=list(Y);Y2[j]=(Y2[j]+1)%N;Y2=tuple(Y2)
          def line_sign(T):
            Q=[0]*3
            for axis,y in zip(others,T):Q[axis]=y
            return sum(z[(*(tuple(Q[i] if i!=a else t for i in range(3))),a)] for t in range(N))%2
          val=sum(dz(tuple(V[i] if i!=a else t for i in range(3)),a,b) for t in range(N))%2
          assert val==lines[Y]^line_sign(Y2)
          strip+=1
# Exact conditional blend and projection difference across gating, independent event weights.
bl=0
for n in range(2,12):
  for seed in range(1,13):
    # Per-observation total mass z, good/bad with distinct source values.
    w=[F(1+(i*seed+2)%9) for i in range(n)];w=[a/sum(w) for a in w]
    e=[F(1+(i+seed)%8,9) for i in range(n)]
    p=[F((i*seed)%7-3,2) for i in range(n)];m=[F((i+seed)**2%9-4,3) for i in range(n)]
    gate=sum(w[i]*e[i] for i in range(n))
    full=sum(w[i]*(e[i]*p[i]+(1-e[i])*m[i])**2 for i in range(n))
    plus=sum(w[i]*e[i]*p[i]**2 for i in range(n))/gate
    assert full-gate*plus==sum(w[i]*((1-e[i])*m[i]**2-e[i]*(1-e[i])*(p[i]-m[i])**2) for i in range(n))
    bl+=1
assert F(4,64)<F(2,16) and F(4)*F(15,16)-2==F(7,4)
print(f"PASS: {cnt} transverse binary cut guards, {strip} exact relative cubical strip identities, {bl} conditional gate blending identities")
