"""Exact finite auxiliary-word Wick pullback and source shift tests."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
from random import Random
rng=Random(143)
def add(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            c[i|j]=c.get(i|j,Q(0))+(-1)**inv*x*y
    return {k:v for k,v in c.items() if v}
one={0:Q(1)}
def exp(a,n):
    c=one;t=one
    for k in range(1,n+1):
        t=scale(mul(t,a),Q(1,k));c=add(c,t)
        if not t:break
    assert not mul(t,a)
    return c
def subst(poly,images):
    out={}
    for mask,c in poly.items():
        t={0:c}
        for i,img in enumerate(images):
            if mask>>i&1:t=mul(t,img)
        out=add(out,t)
    return out
def wick(poly,S,n):
    @lru_cache(None)
    def pf(ids):
        if not ids:return Q(1)
        if len(ids)%2:return Q(0)
        return sum((-1)**(j+1)*S[ids[0]][ids[j]]*pf(ids[1:j]+ids[j+1:]) for j in range(1,len(ids)))
    out={}
    for mask,c in poly.items():
        internal=tuple(i for i in range(n) if mask>>i&1)
        ext=mask>>n
        out=add(out,{ext:c*pf(internal)})
    return out
def skew(n):
    a=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            a[i][j]=Q(rng.randint(-2,2),3);a[j][i]=-a[i][j]
    return a

cases=0
for trial in range(16):
    n=4;N=8;ext=3
    K=[skew(n),skew(n)];c=[Q(2,3),Q(1,2)]
    S=[[sum(c[w]**2*K[w][i][j] for w in range(2)) for j in range(n)] for i in range(n)]
    D=[[K[i//n][i%n][j%n] if i//n==j//n else Q(0) for j in range(N)] for i in range(N)]
    # Original physical λ shift by external odd linear coefficients.
    shift=[{1<<k:Q(rng.randint(-1,1),4) for k in range(ext)} for i in range(n)]
    orig_images=[add({1<<i:Q(1)},{k<<n:v for k,v in shift[i].items()}) for i in range(n)]
    tag_images=[add({1<<i:c[0],1<<(n+i):c[1]},{k<<N:v for k,v in shift[i].items()}) for i in range(n)]
    orig_images += [{1<<(n+k):Q(1)} for k in range(ext)]
    tag_images += [{1<<(N+k):Q(1)} for k in range(ext)]
    # Two arbitrary even polynomials, source-only, mixed and quartic terms.
    W={3:Q(1,5),12:Q(-1,3),15:Q(3,7),17:Q(1,4),34:Q(-2,5),48:Q(2,7), (1<<2)|(1<<3)|(1<<4)|(1<<6):Q(1,6)}
    W=scale(W,Q(trial+1,17))
    a=wick(exp(scale(subst(W,orig_images),-1),(n+ext)//2),S,n)
    b=wick(exp(scale(subst(W,tag_images),-1),(N+ext)//2),D,N)
    assert a==b
    # All original internal Wick monomials, including singular tag blocks.
    for k in range(n+1):
        for ids in combinations(range(n),k):
            mask=sum(1<<i for i in ids)
            assert wick({mask:Q(1)},S,n)==wick(subst({mask:Q(1)},[{1<<i:c[0],1<<(n+i):c[1]} for i in range(n)]),D,N)
            cases+=1
for A,H,p in product([Q(0),Q(1,3),Q(2),Q(7,3)],[Q(3),Q(4),Q(8)],range(1,15)):
    assert p*A**(p-1)*(H-A)<=H**p
print(f"PASS: 16 exact shifted interacting Wick expectations; {cases} pullback monomial moments; 168 marked-leg radius checks")
