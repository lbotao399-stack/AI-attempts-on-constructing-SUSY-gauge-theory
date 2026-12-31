"""Exact finite controls for the broad regular compensated phase obstruction.

No floating point. Gaussian full complex tilt and physical admissibility are
written proofs; checks are finite rational Wick cycles/ratios, Pauli minors,
and real coefficient triangle/cancellation arithmetic.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache

class Q:
    __slots__=('a','b')
    def __init__(self,a=0,b=0): self.a,self.b=F(a),F(b)
    def __add__(s,t):
        if not isinstance(t,Q): t=Q(t)
        return Q(s.a+t.a,s.b+t.b)
    __radd__=__add__
    def __neg__(s): return Q(-s.a,-s.b)
    def __sub__(s,t): return s+-t
    def __mul__(s,t):
        if not isinstance(t,Q): t=Q(t)
        return Q(s.a*t.a-s.b*t.b,s.a*t.b+s.b*t.a)
    __rmul__=__mul__
    def __truediv__(s,t):
        if not isinstance(t,Q): t=Q(t)
        z=t.norm2()
        return s*Q(t.a/z,-t.b/z)
    def norm2(s): return s.a*s.a+s.b*s.b
    def __eq__(s,t):
        if not isinstance(t,Q): t=Q(t)
        return s.a==t.a and s.b==t.b
    def __repr__(s): return f"Q({s.a},{s.b})"

def partitions(seq):
    if not seq:
        yield (); return
    i,*rest=seq
    for size in range(len(rest)+1):
        for cs in combinations(rest,size):
            p=(i,*cs); r=tuple(j for j in rest if j not in cs)
            for q in partitions(r): yield (p,*q)

def pairs(seq):
    if not seq:
        yield (); return
    x,*rest=seq
    for j,y in enumerate(rest):
        for p in pairs(tuple(rest[:j]+rest[j+1:])):
            yield ((x,y),*p)

def connected(pairing,S):
    seen={S[0]}
    while True:
        more=seen | {x[0] for x,y in pairing if y[0] in seen} | {y[0] for x,y in pairing if x[0] in seen}
        if more==seen: return len(seen)==len(S)
        seen=more

def prod(items):
    z=Q(1)
    for x in items: z=z*x
    return z

def fixture(m,salt):
    # Three real quadratic forms per site, nonzero arbitrary signed complex
    # cross entries. Offsite weights satisfy the small-cycle ratio regime.
    n=3*m
    A=[[Q() for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i,n):
            if i==j: q=Q(F(2+(i+salt)%5,3),F((i+salt)%3,20))
            elif i//3==j//3: q=Q(F((i+j+salt)%5-2,30),F((i*7+j+salt)%5-2,40))
            else: q=Q(F((i+j+salt)%5-2,5000),F((i*7+j+salt)%5-2,6000))
            A[i][j]=A[j][i]=q
    counts=[0,0,0]
    @lru_cache(None)
    def value(S,con=False):
        ans=Q()
        if not S: return Q(1)
        for colors in product(range(3),repeat=len(S)):
            slots=tuple((s,k,l) for s,k in zip(S,colors) for l in range(2))
            for p in pairs(slots):
                if con and not connected(p,S): continue
                ans+=prod(A[3*x[0]+x[1]][3*y[0]+y[1]] for x,y in p)
        return ans
    @lru_cache(None)
    def mono(S):
        return prod(sum((A[3*s+j][3*s+j] for j in range(3)),Q()) for s in S)
    @lru_cache(None)
    def normalized(S):
        return value(S)/mono(S)
    @lru_cache(None)
    def polymer(S):
        if len(S)<2:return Q(1)
        return value(S,True)/mono(S)
    for k in range(m+1):
        for S in combinations(range(m),k):
            z=normalized(S)
            w=sum((prod(polymer(p) for p in ps) for ps in partitions(S)),Q())
            assert z==w; counts[0]+=1
            assert z.norm2()>=F(1,4)**k; counts[1]+=1
            for x in S:
                rest=tuple(y for y in S if y!=x)
                assert (z/normalized(rest)-Q(1)).norm2()<=F(1,4)
                counts[2]+=1
    return counts

cs=[0,0,0]
for m in (2,3,4):
    for s in range(3):
        cs=[a+b for a,b in zip(cs,fixture(m,s))]
pauli=0
I=Q(0,1)
for a,b,c in product(range(-3,4),repeat=3):
    assert I*c*(-I*c)-(Q(b)+I*a)*(Q(-b)+I*a)==Q(a*a+b*b+c*c)
    pauli+=1
# Scalar covariance deficit exact formulas in actual positive-eigenvalue basis.
tilt=0
for l in range(1,11):
    for k in range(1,11):
        lam=F(l,7); t=F(k,101)
        at=Q(lam*lam)/(Q(1)-2*I*t*lam)
        ct=Q(lam)/(Q(1)-2*I*t*lam)
        assert ct-Q(lam)==2*I*t*at
        assert at.a==lam**2/(1+4*t*t*lam*lam)
        tilt+=1
print("PASS exact partitions/lower/ratios",*cs,"Pauli",pauli,"tilt",tilt)
