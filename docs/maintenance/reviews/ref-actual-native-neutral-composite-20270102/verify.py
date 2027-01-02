from fractions import Fraction as F
from itertools import product,combinations
from random import Random
rng=Random(31)
def add(a,b):
    c=a.copy()
    for x,v in b.items():c[x]=c.get(x,0)+v
    return {x:v for x,v in c.items() if v}
def scale(a,k):return {x:v*k for x,v in a.items() if v*k}
def mul(A,B):return {k:v for k,v in ((k,sum(a*b for (i,j),a in A.items() for (l,m),b in B.items() if i==k[0] and j==l and m==k[1])) for k in {(i,m) for i,j in A for l,m in B if j==l}) if v}
def op(n,i,put):
    return {(s^(1<<i),s):(-1)**((s&((1<<i)-1)).bit_count()) for s in range(1<<n) if bool(s&(1<<i))!=put}
def sumops(terms):
    z={}
    for a in terms:z=add(z,a)
    return z
def act(A,v):
    u={}
    for (i,j),a in A.items():
        if j in v:u[i]=u.get(i,0)+a*v[j]
    return {i:a for i,a in u.items() if a}
def chain(ops,v):
    for o in reversed(ops):v=act(o,v)
    return v
checks=0
n=3
for occ in range(1<<n):
    puts=[op(n,i,True) for i in range(n)]
    takes=[op(n,i,False) for i in range(n)]
    for _ in range(120):
        aa=[[F(rng.randrange(-2,3)) for i in range(n)] for j in range(4)]
        bb=[[F(rng.randrange(-2,3)) for i in range(n)] for j in range(4)]
        if _%2==0:
            for j in (0,1):bb[j]=[0]*n
            for j in (2,3):aa[j]=[0]*n
        r=[sumops([scale(puts[i],a[i]) for i in range(n)]+[scale(takes[i],b[i]) for i in range(n)]) for a,b in zip(aa,bb)]
        c=[sumops([scale(puts[i],a[i]) for i in range(n) if not occ>>i&1]+[scale(takes[i],b[i]) for i in range(n) if occ>>i&1]) for a,b in zip(aa,bb)]
        def k(i,j):return sum(bb[i][v]*aa[j][v] if not occ>>v&1 else bb[j][v]*aa[i][v] for v in range(n))
        psi={occ:F(1)}
        out=chain(c,psi)
        for i,j in combinations(range(4),2):
            others=[c[v] for v in range(4) if v not in (i,j)]
            out=add(out,scale(chain(others,psi),(-1)**(j-i-1)*k(i,j)))
        out=add(out,scale(psi,k(0,1)*k(2,3)-k(0,2)*k(1,3)+k(0,3)*k(1,2)))
        assert chain(r,psi)==out
        checks+=1
print("PASS",checks,"exact rational ordered four-leg normal-order identities including all ranks/repeated labels")
