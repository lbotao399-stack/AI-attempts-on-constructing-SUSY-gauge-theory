"""Exact rational finite checks for Huber threshold, row and reserve algebra."""
from fractions import Fraction as Q
from random import Random
rng=Random(20270102)
def H(t,r):
    r=abs(r)
    return r*r if r<=t else 2*t*r-t*t
for _ in range(2000):
    ti=Q(rng.randrange(1,30),rng.randrange(1,30))
    to=Q(rng.randrange(1,30),rng.randrange(1,30))
    r=Q(rng.randrange(50),rng.randrange(1,30))
    rho=Q(rng.randrange(1,30),30)
    x=Q(rng.randrange(-30,30),rng.randrange(1,30))
    y=Q(rng.randrange(-30,30),rng.randrange(1,30))
    e=Q(rng.randrange(1,30),rng.randrange(1,30))
    assert min(r*r,ti*r)<=H(ti,r)<=min(r*r,2*ti*r)
    assert H(ti,rho*r)==rho*rho*H(ti/rho,r)
    assert H(ti,rho*r)<=rho*max(rho,ti/to)*H(to,r)
    assert H(ti,x+y)<=(1+e)*H(ti,x)+(1+1/e)*H(ti,y)
    assert H(ti,abs(x)+abs(y))<=2*(H(ti,x)+H(ti,y))
for _ in range(450):
    n=rng.randrange(1,9); m=rng.randrange(1,9)
    rho=Q(rng.randrange(1,30),30)
    b=[[Q(rng.randrange(10),9*n)*rho for j in range(n)] for i in range(m)]
    w=[Q(rng.randrange(10),rng.randrange(1,10)) for i in range(m)]
    k=[Q(rng.randrange(-10,10),rng.randrange(1,10)) for j in range(n)]
    ti=Q(rng.randrange(1,10),rng.randrange(1,10))
    to=Q(rng.randrange(1,10),rng.randrange(1,10))
    wnew=[max(rho,ti/to)*sum(w[i]*b[i][j] for i in range(m)) for j in range(n)]
    assert sum(wnew)<=rho*max(rho,ti/to)*sum(w)
    assert sum(w[i]*H(ti,sum(a*s for a,s in zip(b[i],k))) for i in range(m))<=sum(wnew[j]*H(to,k[j]) for j in range(n))
for _ in range(600):
    t=Q(rng.randrange(1,10),rng.randrange(1,10))
    r=[Q(rng.randrange(30),rng.randrange(1,10)) for i in range(4)]
    assert H(t,sum(r))<=4*sum(H(t,s) for s in r)
    # Small direct square, normalized sqrt(c_d)=1. General coefficient
    # follows by rescaling. Large clipped direct portion ≥3/4 b_f t r.
    r0=Q(rng.randrange(30),rng.randrange(1,10))
    v=Q(rng.randrange(-10,10),10)*t
    e=Q(rng.randrange(1,10),rng.randrange(1,10))
    if r0<=t:
        assert H(t,r0)<=(1+e)*H(t,v)+(1+1/e)*(r0-v)**2
    else:
        b=Q(rng.randrange(1,10),rng.randrange(1,10))
        D=Q(3,4)*b*t*r0
        assert H(t,r0)<=Q(8,3)/b*D
print('PASS 2000 rational Huber scale, threshold and two-vector inequalities')
print('PASS 450 exact inhomogeneous row weight and cross-scale contractions')
print('PASS 600 four-tile and clipped direct source algebra checks')
# Exact weighted extension (5) on correlated finite positive laws;
# exp(X_e) are represented by rational values ≥1, with rational weights.
from itertools import combinations, product
for _ in range(130):
    d=rng.randrange(1,7); n=rng.randrange(2,9)
    p=[Q(rng.randrange(1,12)) for i in range(n)]
    p=[u/sum(p) for u in p]
    vals=[[Q(rng.randrange(1,7)) for j in range(d)] for i in range(n)]
    a=[Q(rng.randrange(11),10) for j in range(d)]
    C=Q(6)
    def prodq(u):
        out=Q(1)
        for x in u: out*=x
        return out
    # arbitrary correlated samples; joint moment cap C^|J| holds here
    # by finite bounded values (diagnostic only, not actual fiber).
    for m in range(d+1):
        for J in combinations(range(d),m):
            assert sum(pi*prodq(v[j] for j in J) for pi,v in zip(p,vals))<=C**m
    E=sum(pi*prodq(1-aj+aj*vj for aj,vj in zip(a,v)) for pi,v in zip(p,vals))
    expansion=Q(0)
    for bits in product((0,1),repeat=d):
        J=[j for j,b in enumerate(bits) if b]
        coeff=prodq(a[j] if bits[j] else 1-a[j] for j in range(d))
        expansion+=coeff*sum(pi*prodq(v[j] for j in J) for pi,v in zip(p,vals))
    assert E==expansion<=prodq(1-aj+C*aj for aj in a)
print('PASS 130 exact correlated weighted-mask expansions without independence')
# Native chord-to-quaternion small-branch coefficient exact: squared
# k = r²(1-r²/4), so no square-root approximation is required in this check.
for i in range(1,20):
    t=Q(i,40)
    e=Q(1,4)
    assert 1/(1-t*t/4)<=1+e
    for j in range(21):
        r=t*Q(j,20)
        ksq=r*r*(1-r*r/4)
        assert r*r<=(1+e)*ksq
print('PASS 399 exact native chord-to-quaternion squared inequalities')
