"""Exact local scalar capacities, rational finite checks for weighted Ward helper."""
from itertools import product
import sympy as s
R=s.Rational
def box(lengths):
    pts=list(product(*(range(k) for k in lengths))); ids={x:i for i,x in enumerate(pts)}
    W=s.zeros(len(pts))
    for x in pts:
        i=ids[x]
        for axis in range(4):
            y=list(x);y[axis]+=1;j=ids.get(tuple(y))
            if j is not None:
                W[i,i]+=R(1,2);W[j,j]+=R(1,2)
                W[i,j]-=R(1,2);W[j,i]-=R(1,2)
    return pts,W
for lengths in ((2,2,2,2),(2,2,2,3),(3,3,3,3)):
    pts,W=box(lengths)
    lam=R(1,min(lengths)**2)
    A=W+lam*s.eye(len(pts));G=A.inv(method="DM")
    assert A*G==s.eye(len(pts))
    V=s.zeros(len(pts));V[0,0]=R(1,16);V[-1,-1]=R(1,33)
    cap=sum(V[i,i]*G[i,i] for i in range(len(pts)))
    assert cap<1
    # Strict PSD if the two rank-one loads do not share a saturated vector.
    _,ds=(cap*A-V).LDLdecomposition(hermitian=True)
    assert all(ds[i,i]>0 for i in range(len(pts)))
    ww=s.Matrix([R(i+3,31)+s.I*R(i%7,17) for i in range(len(pts))])
    assert s.expand((ww.H*(cap*A-V)*ww)[0])>0
    n=len(pts);P0=s.ones(n,n)/n
    G0=(W+P0).inv(method="DM")-P0
    assert W*G0==s.eye(n)-P0 and G0*P0==s.zeros(n)
    eta=2*sum(V[i,i]*G0[i,i] for i in range(n))
    kap=2*s.trace(V)/n
    assert eta<1
    _,d0=(eta*W+kap*s.eye(n)-V).LDLdecomposition(hermitian=True)
    assert all(d0[i,i]>0 for i in range(n))
    print(lengths,"capacity",cap,"mean-zero capacity",eta,"density leak",kap,"exact all-vector LDL positivity")
# Cauchy conservative dyadic arithmetic constants for periodic reflected rectangle.
for ell in (1,2,3,5,19,37):
    j=2*ell
    assert R(1+5*j*(j+1),ell**2)<=31
print("three exact Neumann-box fixtures pass; full cutoff orientation is proved analytically")
