"""Exact finite checks for SAME conditional product/cumulant identities.

The finite probabilities and scalar tail functions here are algebra fixtures,
NOT physical Wilson-Majorana probability simulations. Periodic set fixtures
check the selected-pad locality rule used in the written actual-source proof.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
from functools import lru_cache
rng=Random(143)

@lru_cache(None)
def parts(n):
    if n==0: return ((),)
    out=[]
    for p in parts(n-1):
        out.append(p+((n-1,),))
        for j in range(len(p)):
            out.append(p[:j]+(p[j]+(n-1,),)+p[j+1:])
    return tuple(out)

def moment(prob,fs):
    return sum((p*prod(f[x] for f in fs) for x,p in enumerate(prob)),F(0))

def prod(xs):
    z=F(1)
    for x in xs:z*=x
    return z

def cumul(prob,fs):
    return sum(((-1)**(len(p)-1)*factorial(len(p)-1)*
                prod(moment(prob,[fs[i] for i in b]) for b in p)
                for p in parts(len(fs))),F(0))

# Same-held tower, arbitrary factors depending on active variables, all
# finite original terms kept. Check three-factor correction explicitly.
tower=shifts=0
for _ in range(160):
    # two held bits h and four active atoms a, with arbitrary joint law
    weights=[rng.randrange(1,11) for _ in range(8)]
    prob=[F(w,sum(weights)) for w in weights]
    fs=[[F(rng.randrange(-4,5),3) for _ in range(8)] for j in range(3)]
    gate=[rng.randrange(2) for _ in range(2)]
    left=right=rep=F(0)
    for y in range(2):
        sl=slice(4*y,4*y+4)
        p_y=sum(prob[sl])
        q=[p/p_y for p in prob[sl]]
        a,b,c=[f[sl] for f in fs]
        Fm,Rm=moment(q,[a]),moment(q,[b,c])
        full=moment(q,[a,b,c])
        cov=full-Fm*Rm
        pair=sum(q[i]*q[j]*(a[i]-a[j])*(b[i]*c[i]-b[j]*c[j])
                 for i in range(4) for j in range(4))/2
        assert cov==pair
        # partition terms containing the first occurrence in a nonsingleton
        assert cov==cumul(q,[a,b,c])+cumul(q,[a,b])*moment(q,[c])+cumul(q,[a,c])*moment(q,[b])
        Q=F(rng.randrange(-3,4),5)
        left+=p_y*full
        right+=p_y*(Q*Rm+(1-gate[y])*(full-Q*Rm)+gate[y]*(Fm-Q)*Rm+gate[y]*cov)
        rep+=p_y*gate[y]*pair
        assert cumul(q,[a,b])==cumul(q,[[x-Q for x in a],b])
        assert cumul(q,[a,b,c])==cumul(q,[[x-Q for x in a],b,c])
        shifts+=2
    assert left==right
    tower+=1

# Exact formal tilted conditional cumulants, source grades fixed, ordinary
# scalar t tail expansion to order K. Polynomial arithmetic is rational.
K=3
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(c,a):return [c*x for x in a]
def mul(a,b):return [sum((a[i]*b[j-i] for i in range(j+1)),F(0)) for j in range(K+1)]
one=[F(1)]+[F(0)]*K
def div(a,b):
    q=[F(0)]*(K+1)
    for j in range(K+1):q[j]=(a[j]-sum((b[i]*q[j-i] for i in range(1,j+1)),F(0)))/b[0]
    return q
def tm(prob,fs,W):
    p=[moment(prob,fs+[W]*j)/factorial(j) for j in range(K+1)]
    d=[moment(prob,[W]*j)/factorial(j) for j in range(K+1)]
    return div(p,d)
def tc(prob,fs,W):
    r=[F(0)]*(K+1)
    for part in parts(len(fs)):
        a=one
        for b in part:a=mul(a,tm(prob,[fs[i] for i in b],W))
        r=add(r,scale((-1)**(len(part)-1)*factorial(len(part)-1),a))
    return r

tilted=0
for _ in range(30):
    prob=[F(1,4)]*4
    fs=[[F(rng.randrange(-3,4),4) for _ in prob] for j in range(3)]
    W=[F(rng.randrange(-3,4),8) for _ in prob]
    for m in range(1,4):
        actual=tc(prob,fs[:m],W)
        ref=[cumul(prob,fs[:m]+[W]*n)/factorial(n) for n in range(K+1)]
        assert actual==ref
        tilted+=K+1
# Noninteracting truncated factors and a bridging tail; disconnected
# connected-log terms vanish before signs are discarded.
prob=[F(1,4)]*4
U=[F(-1),F(-1),F(1),F(1)]
V=[F(-1),F(1),F(-1),F(1)]
W=[u*v for u,v in zip(U,V)]
assert cumul(prob,[U,V])==0
assert cumul(prob,[U,V,W])==1
assert cumul(prob,[U,U,V,V])==0
assert tc(prob,[U,V],W)[1]==1
# Old per-ball gates cannot be used as held gates of their union.
# g1 tests held site 2, which is active in A2.
A1={0,1}; A2={1,2}; old_held={2}
assert old_held.isdisjoint(A1) and not old_held.isdisjoint(A1|A2)

# Exact selected pad locality on a periodic line: any selected pad affecting
# a tail's active/near membership intersects the actual tail support.
geo=0
for n in (43,61,83):
  for _ in range(100):
    d=rng.randrange(1,7); B=rng.randrange(1,5)
    centers=[rng.randrange(n) for i in range(d)]
    dist=lambda x,y:min((x-y)%n,(y-x)%n)
    As=[{u for u in range(n) if dist(u,c)<=B} for c in centers]
    Ps=[{u for u in range(n) if dist(u,c)<=3*B} for c in centers]
    A=set().union(*As); P=set().union(*Ps)
    root=rng.randrange(n); rad=rng.randrange(0,6)
    X={u for u in range(n) if dist(u,root)<=rad}
    relevant=[i for i in range(d) if X&Ps[i]]
    A_local=set().union(*(As[i] for i in relevant))
    P_local=set().union(*(Ps[i] for i in relevant))
    assert (bool(X&A),X<=P)==(bool(X&A_local),X<=P_local)
    # Complete scalar collar subset of each P_i; union gate tests only held.
    pads=[{u for u in range(n) if dist(u,c)<=B+1} for c in centers]
    held=set().union(*pads)-A
    assert not (held&A)
    geo+=1

# Exact finite combinatorial upper bound used for fixed d tail lists.
fac=0
for d in range(1,11):
  for n in range(0,31):
    assert factorial(d+n)//factorial(n) <= factorial(d)*2**(d+n)
    fac+=1
for q in range(1,8):
    assert sum(factorial(len(p)-1) for p in parts(q))<=factorial(q)*2**(q-1)
    fac+=1
print(f"PASS {tower} exact same-held joint towers, {shifts} deterministic-shift cumulants, {tilted} tilted conditional cumulant coefficients, disconnected/bridge and gate negatives, {geo} periodic selected membership/collar cases, {fac} factorial bounds")
