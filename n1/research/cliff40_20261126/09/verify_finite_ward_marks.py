"""Exact finite sign, contact, squarefree J and word-tag pullback controls.
Not a physical lattice measure or continuum computation."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from random import Random
rng=Random(143028)
def add(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,c): return {k:v*c for k,v in a.items() if v*c}
one={0:Q(1)}
def var(i): return {1<<i:Q(1)}
def mul(a,b,odd):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            ii=i&odd; jj=j&odd
            inv=sum((jj&((1<<k)-1)).bit_count() for k in range(ii.bit_length()) if ii>>k&1)
            c[i|j]=c.get(i|j,Q(0))+(-1)**inv*x*y
    return {k:v for k,v in c.items() if v}
def prod(xs,odd):
    a=one
    for x in xs:a=mul(a,x,odd)
    return a
def exp(a,n,odd):
    t=one;c=one
    for k in range(1,n+1):
        t=scale(mul(t,a,odd),Q(1,k));c=add(c,t)
    assert not mul(t,a,odd)
    return c
def subst(f,images,odd):
    out={}
    for m,c in f.items():
        p={0:c}
        for i in range(m.bit_length()):
            if m>>i&1:p=mul(p,images[i],odd)
        out=add(out,p)
    return out
def wick(f,S,n):
    @lru_cache(None)
    def pf(ids):
        if not ids:return Q(1)
        if len(ids)%2:return Q(0)
        return sum((-1)**(k+1)*S[ids[0]][ids[k]]*pf(ids[1:k]+ids[k+1:]) for k in range(1,len(ids)))
    out={}
    for m,c in f.items():
        out=add(out,{m>>n:c*pf(tuple(i for i in range(n) if m>>i&1))})
    return out
def skew(n):
    s=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            s[i][j]=Q(rng.randrange(-3,4),5);s[j][i]=-s[i][j]
    return s
# odd, even, odd, odd marked homogeneous observables, actual order preserved
parity=(1,0,1,1)
def oddmask(n):
    return (1<<(n+2))-1 | sum(p<<(n+2+i) for i,p in enumerate(parity))
def marks(obs,n):
    return [mul(var(n+2+i),o,oddmask(n)) for i,o in enumerate(obs)]
def get(f,n,s):
    # canonical variables before marks in storage; move tags to the left
    m=s<<(n+2)
    o=sum(parity[i] for i in range(4) if s>>i&1)
    return {k&((1<<(n+2))-1):v*(-1)**(o*(k&((1<<(n+2))-1)).bit_count())
            for k,v in f.items() if k>> (n+2)==s}
cases=0
for tr in range(32):
    n=4;N=8;s=skew(n);t=skew(n);a=Q(2,3);b=Q(1,3)
    S=[[a*a*s[i][j]+b*b*t[i][j] for j in range(n)] for i in range(n)]
    K=[[ (s[i%n][j%n] if i<n else t[i%n][j%n]) if i//n==j//n else Q(0) for j in range(N)] for i in range(N)]
    shift=[{1<<k:Q(rng.randrange(-2,3),7) for k in range(2)} for _ in range(n)]
    def sh(i,N):return {k<<N:v for k,v in shift[i].items()}
    im=[add(var(i),sh(i,n)) for i in range(n)]+[var(n+i) for i in range(6)]
    iw=[add({1<<i:a,1<<(n+i):b},sh(i,N)) for i in range(n)]+[var(N+i) for i in range(6)]
    O=[{1:Q(2),2:Q(-1)}, {3:Q(1),12:Q(-2)}, {7:Q(3),14:Q(1),8:Q(2)}, {4:Q(1),8:Q(-2)}]
    mapped=[subst(o,im,oddmask(n)) for o in O]
    tagged=[subst(o,iw,oddmask(N)) for o in O]
    m=marks(mapped,n);mt=marks(tagged,N)
    f=exp(sum_poly:=__import__('functools').reduce(add,m,{}),4,oddmask(n))
    fw=exp(__import__('functools').reduce(add,mt,{}),4,oddmask(N))
    assert f==prod([add(one,x) for x in m],oddmask(n))
    assert fw==prod([add(one,x) for x in mt],oddmask(N))
    assert wick(f,S,n)==wick(fw,K,N)
    for mask in range(16):
        inds=[i for i in range(4) if mask>>i&1]
        o=sum(parity[i] for i in inds)
        expected=scale(prod([mapped[i] for i in inds],oddmask(n)),(-1)**(o*(o-1)//2))
        assert get(f,n,mask)==expected
        # All contacts and means retained by exact Wick operation.
        assert wick(get(f,n,mask),S,n)==get(wick(f,S,n),0,mask)
        cases+=1
# Repeated commuting-source extraction: (z1+...+zr)^r = r! z1...zr.
for r in range(1,9):
    js=__import__('functools').reduce(add,[var(i) for i in range(r)],{})
    assert prod([js]*r,0)=={(1<<r)-1:Q(factorial(r))}
# Explicit cubic conditional Wick formula, with odd means.
cubic=0
for tr in range(40):
    S=skew(3);mean=[{1<<k:Q(rng.randrange(-2,3),5) for k in range(3)} for _ in range(3)]
    images=[add(var(i),{k<<3:v for k,v in mean[i].items()}) for i in range(3)]
    got=wick(prod(images,(1<<6)-1),S,3)
    expect=add(prod(mean,7),add(scale(mean[2],S[0][1]),add(scale(mean[1],-S[0][2]),scale(mean[0],S[1][2]))))
    assert got==expect
    cubic+=1
# Negative controls: incorrect odd sign and dropped contact both differ.
S=[[Q(0),Q(2)],[Q(-2),Q(0)]]
o=[var(0),var(1)];f=prod([add(one,mul(var(2+i),x,15)) for i,x in enumerate(o)],15)
assert f[15]==-1 and wick(f,S,2)[3]==-2
assert wick(f,S,2).get(3)!=0
# Integer conservative physical row prices, independent of lattice volume.
assert 4*6*8*3==576 and 4*6*4==96 and 4*(4*4+54)==280
assert 576+96+280+288==1240 and Q(4*3*(48+96),4)==432
print(f"PASS: 32 exact mixed-parity word-tagged shifts; {cases} subset/order/Wick controls; 8 commuting factorials; {cubic} cubic mean/contact signatures; 2 negatives and row arithmetic")
