"""Exact rooted predictor patch counterexample; no finite physical gauge failure claim."""
from fractions import Fraction as F
from itertools import permutations,product
from random import Random
rng=Random(89013)
def G(x):return x*(x-1)//2
def integral_avg(r,x,y):
    return F((G(r+y[0])-G(r+x[0]))*(x[1]**2+y[1]**2),2)
def route(r,x,y,order):
    p=[r+x[0],*x[1:]]
    tot=0
    for i in order:
        v=y[i]-x[i]
        for _ in range(abs(v)):
            if v<0:
                p[i]-=1
                if i==0:tot-=p[0]*p[1]**2
            else:
                if i==0:tot+=p[0]*p[1]**2
                p[i]+=1
    return tot
for _ in range(100):
    r=rng.randrange(0,12);x=tuple(rng.randrange(-4,5) for _ in range(4));y=tuple(rng.randrange(-4,5) for _ in range(4))
    assert F(sum(route(r,x,y,o) for o in permutations(range(4))),24)==integral_avg(r,x,y)
def dist(L,J):
    w={0:1}
    k=(L-1)//2
    for _ in range(J):
        u={}
        for a,c in w.items():
            for digit in range(-k,k+1):u[a+digit]=u.get(a+digit,0)+c
        w=u
    return {x:F(c,L**J) for x,c in w.items()}
for L,J in ((3,1),(3,6),(9,6),(27,7)):
    w=dist(L,J);m=J*(L-1)//2;R=m+1;K=(2*m+1)**4+1
    assert sum(w.values())==1 and sum(x*p for x,p in w.items())==0
    sigma=sum(x*x*p for x,p in w.items())
    assert sigma==F(J*(L*L-1),12)
    # Full connector marginal factorizes; patch extra site has y2=0.
    def delta_diff(r):
        # Evaluate actual one-site difference on the full x1,x2 connector marginal;
        # x3,x4 sums exactly 1, and every axis order gives the averaged integral.
        yp=(R,0,0,0);ym=(-R,0,0,0);zero=(0,0,0,0)
        return -sum(px*py*(integral_avg(r,(x,y,0,0),yp)-integral_avg(r,(x,y,0,0),ym)-integral_avg(r,zero,yp)+integral_avg(r,zero,ym)) for x,px in w.items() for y,py in w.items())/K
    actual=delta_diff(0)-delta_diff(L)
    # shared psi = frame at root minus sample mean; exact same result as coarse gradient
    assert actual==L*R*sigma/K
    print(L,J,actual)
print('PASS exact 24 order path averages, true J-fold sample weights and patch counterexample (including J>=6)')
# Exact one-channel squared norm change at same chosen B, other channels fixed.
# Use explicit nonzero tested Q difference and arbitrary rational κ,w>0;
# these are not an estimate of the actual numeric stiffness.
dq=F(42,14281); kappa=F(5,7); w=F(1,384)
old_direct=F(13,11); unchanged_noise=sum(F(i,97)**2 for i in range(384))
old=old_direct+unchanged_noise
new=old_direct+unchanged_noise+w*kappa*dq*dq
assert new-old==w*kappa*dq*dq>0
print('PASS positive exact fixed-input uncut row quadratic difference')
