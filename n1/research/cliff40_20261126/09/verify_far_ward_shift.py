#!/usr/bin/env python3
"""Exact finite controls for FarWardShift.lean / far_ward_shift.md.
No floating approximations or inference of infinite-volume lattice theorem."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict
from math import comb
rng=Random(1702)

def add(*ps):
    o=defaultdict(F)
    for p in ps:
        for k,c in p.items(): o[k]+=c
    return {k:c for k,c in o.items() if c}
def scale(p,c): return {k:c*v for k,v in p.items() if c*v}
def mul(p,q):
    o=defaultdict(F)
    for a,x in p.items():
        for b,y in q.items():
            if a&b: continue
            sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            o[a|b]+=x*y*sign
    return {k:c for k,c in o.items() if c}
def mon(*indices):
    p={0:F(1)}
    for i in indices: p=mul(p,{1<<i:F(1)})
    return p

def exterior_fixture(n):
    # [p_0...p_n-1, aux_0...aux_n-1, zeta,chi, lambda_0...lambda_n-1]
    pbits=(1<<n)-1; base=2*n+2; lbits=pbits<<base; abits=pbits<<n
    def integ(P):
        return {k^lbits:v for k,v in P.items() if k&lbits==lbits}
    def substitute(P):
        o={}
        for mask,c in P.items():
            ids=[base+i if i<n else i for i in range(base+n) if mask>>i&1]
            o=add(o,scale(mon(*ids),c))
        return o
    exp={0:F(1)}
    for i in range(n): exp=mul(exp,add({0:F(1)},mon(n+i,base+i)))
    def diag(W):
        o=defaultdict(F)
        for mask,c in W.items():
            I=mask&pbits; J=(mask&abits)>>n
            if I==J:
                k=I.bit_count(); o[mask^(I|(J<<n))]+=c*(-1)**(k*(k-1)//2)
        return {k:v for k,v in o.items() if v}
    # exhaustive all monomials not containing aux variables, then random full sums
    count=0
    for mask in range(1<<(base+n)):
        if mask&abits: continue
        P={mask:F(1)}; assert diag(integ(mul(exp,P)))==integ(substitute(P)); count+=1
    for _ in range(50):
        P=add(*({rng.randrange(1<<(base+n))&~abits:F(rng.randrange(-3,4),rng.randrange(1,5))} for i in range(20)))
        W=integ(mul(exp,P)); D=diag(W)
        assert D==integ(substitute(P))
        H,R=F(2,3),F(3,2)
        assert sum(map(abs,D.values()))<=sum(abs(c)*H**(k&pbits).bit_count()*R**(k&abits).bit_count() for k,c in W.items())
        count+=1
    return count

# Direct lost-term witness: zeta,chi,l1,l2; E z²=1.
assert mul(mon(0,2),mon(1,3))=={15:F(-1)}
assert not (mon(1,3).get(15))
counts=[exterior_fixture(n) for n in (2,4,6)]

# Distinct support multiplicativity of diagonal extraction, including interleaved labels.
def diag(W,n):
    o=defaultdict(F); l=(1<<n)-1
    for m,c in W.items():
        I=m&l; J=(m>>n)&l
        if I==J: o[m^(I|(J<<n))]+=c*(-1)**comb(I.bit_count(),2)
    return {m:c for m,c in o.items() if c}
assert diag(mon(0,2),1)=={} and diag(mon(1,3),1)=={}
assert diag(mul(mon(0,2),mon(1,3)),1)=={12:F(-1)}
for _ in range(400):
    n=6; A={0,2,4}; B={1,3,5}
    # only EVEN polynomials with disjoint ext/source supports
    def randpoly(S,ext):
        vals=list(S|{n+i for i in S}|ext)
        return add(*({sum(1<<i for i in vals if rng.randrange(2)):F(rng.randrange(-4,5))} for j in range(15)))
    u={k:c for k,c in randpoly(A,{12,13}).items() if k.bit_count()%2==0}; v={k:c for k,c in randpoly(B,{14,15}).items() if k.bit_count()%2==0}
    assert diag(mul(u,v),n)==mul(diag(u,n),diag(v,n))

# Exact matrices over even commuting squarefree tags. Use induced row norm,
# an exact rational analogue of the op norm used in grouped powers.
def cmul(p,q):
    o=defaultdict(F)
    for a,x in p.items():
        for b,y in q.items():
            if not a&b: o[a|b]+=x*y
    return {k:c for k,c in o.items() if c}
def matmul(A,B):
    return [[add(*(cmul(a,b) for a,b in zip(row,col))) for col in zip(*B)] for row in A]
def ident(n):return [[{0:F(1)} if i==j else {} for j in range(n)] for i in range(n)]
def norm(A):
    keys={k for row in A for p in row for k in p}
    return sum(max(sum(abs(p.get(k,F(0))) for p in row) for row in A) for k in keys)
for _ in range(150):
    n=3; r=F(3,4)
    A=[[{0:F(rng.randrange(-3,4),12)} for j in range(n)] for i in range(n)]
    E=[[{1<<k:F(rng.randrange(-1,2),60) for k in range(3)} for j in range(n)] for i in range(n)]
    assert norm(A)<=r
    eps=norm(E); assert eps<=F(3,20)
    T=[[add(a,e) for a,e in zip(ar,er)] for ar,er in zip(A,E)]
    P=ident(n)
    for k in range(9):
        assert norm(P)<=(r+eps)**k
        P=matmul(P,T)

# Collar compression exact, including random commuting positive-degree perturbations.
for _ in range(60):
    n=11; S={4,5}; Z=set(range(1,9)); T=[]
    for i in range(n):
        T.append([add({0:F(rng.randrange(-2,3),8)},{1:F(rng.randrange(-1,2),40)}) if abs(i-j)<=1 else {} for j in range(n)])
    TZ=[[p if i in Z and j in Z else {} for j,p in enumerate(row)] for i,row in enumerate(T)]
    P=ident(n); Q=ident(n)
    for k in range(1,4):
        P=matmul(P,T); Q=matmul(Q,TZ)
        assert all(P[i][j]==Q[i][j] for i in S for j in range(n))

# Partial nilpotent regression identity, one concrete correlated rational Gaussian.
# C=[[1,1/2],[1/2,1]], T={1}; m=(z1,z1/2), residual variance 3/4.
# Coefficient of mark b=(b1,b2) for H=z1^h, G=z2^g; marks not divided.
def mom(k):
    if k%2:return F(0)
    v=F(1)
    for j in range(1,k,2):v*=j
    return v
def mixed(h,g):return sum(F(comb(g,j))*F(1,2)**(g-j)*mom(h+g-j)*F(3,4)**(j//2)*mom(j) for j in range(g+1) if j%2==0)
for h,g in product(range(8),repeat=2):
    # b1 coefficient entirely held; b2 includes held and shifted independent residual.
    for u,v in ((F(1),F(0)),(F(0),F(1)),(F(2,3),F(-4,5))):
        lhs=u*mixed(h+1,g)+v*mixed(h,g+1)
        rhs=(u+v/2)*mixed(h+1,g)+(F(3,4)*v*g*mixed(h,g-1) if g else 0)
        assert lhs==rhs
print('PASS exterior matching',counts,'disjoint signs=400, lost-term witness=1, nonmultiplicative witness=1, grouped powers=1350, collar=180, regression=192')
