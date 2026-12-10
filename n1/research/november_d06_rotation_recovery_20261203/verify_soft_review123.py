"""Independent finite support audit, direct orientation fibers rather than row-rank argument."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from operator import xor
from math import prod
nc=nrows=0
for n in range(1,6):
    pair=list(combinations(range(n),2))
    for free in product(range(8),repeat=n-1):
        cols=free+(reduce(xor,free,0),)
        fibers={}
        for s in range(1<<n):
            a=reduce(xor,(cols[i] for i in range(n) if (s>>i)&1),0)
            fibers.setdefault(a,[]).append(s)
        chars={sum((((a&c).bit_count()%2)<<i) for i,c in enumerate(cols)) for a in range(8)}
        support=[(i,j) for i,j in pair if (1<<i)^(1<<j) in chars]
        assert len(support)<=6
        for vals in fibers.values():
            for i,j in pair:
                e=sum((-1)**(((s>>i)^(s>>j))&1) for s in vals)
                assert (abs(e)==len(vals)) == ((i,j) in support)
                if (i,j) not in support:assert e==0
                nrows+=1
        nc+=1
# direct positive weighted closed bridges, anchors break product constraint across intervals
nk=0
for seed in range(1,20):
  n=4
  rows=[[F(1+((i+seed)*(g+2)**2%7)) for g in range(8)] for i in range(n)]
  ff=[[F(((i+3)*(g+seed)%11)-4,3) for g in range(8)] for i in range(n)]
  worlds=[]
  for ds in product(range(8),repeat=n-1):
    x=ds+(reduce(xor,ds,0),);w=prod(rows[i][x[i]] for i in range(n));worlds.append((x,w))
  for target in range(8):
    xs=[(x,w) for x,w in worlds if x[0]^x[1]==target];z=sum(w for _,w in xs)
    for i in (0,1):
      for j in (2,3):
        a=sum(w*ff[i][x[i]] for x,w in xs)
        b=sum(w*ff[j][x[j]] for x,w in xs)
        c=sum(w*ff[i][x[i]]*ff[j][x[j]] for x,w in xs)
        assert c*z==a*b
        nk+=1
# exact polynomial factor for any admissible cosine rational surrogate c.
nr=0
for c in [F(1)-F(i,1000) for i in range(1,76)]:
    T2=lambda x:2*x*x-1
    T4=lambda x:8*x**4-8*x*x+1
    r=(c-T2(c))/(T2(c)-T4(c))
    for t in [F(i,14) for i in range(-14,15)]:
        P=t-(1+r)*T2(t)+r*T4(t)
        assert P==(t-1)*(t-c)*(8*r*(t*t+t*c+c*c)+8*r*(t+c)-2-2*r)
        nr+=1
print(f"exact independent {nc} row systems, {nrows} orientation pair fibers, {nk} anchor cross-covariances, {nr} stencil checks")
