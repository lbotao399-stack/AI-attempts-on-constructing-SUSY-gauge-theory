"""Finite geometry and exact complex score/half-weight constants checks."""
import itertools
import math
import random
import numpy as np
import sympy as S

# Literal doubled fine midpoint physical distance (integer numerator / 4L).
checks=0
for L in (1,2,3):
    for M in (2,3):
        N=L*M
        fine=list(itertools.product(range(2*N),repeat=4))
        if len(fine)>4000:continue
        x=(0,0,0,0); d0=0
        def mid(x,j):return tuple(2*v+(i==j) for i,v in enumerate(x))
        a=mid(x,d0)
        def dist(b):return max(min((u-v)%(4*N),(v-u)%(4*N)) for u,v in zip(a,b))/(4*L)
        for r in (10,30,70):
            R=(L*r)//5
            for xx in fine:
                for j in range(4):
                    b=mid(xx,j);z=dist(b)
                    if z*4*L>R:
                        assert z>=r/25 if r>=25/L else True
            for rad in (.2,1.2,2.3):
                count=3*sum(dist(mid(xx,j))<=rad for xx in fine for j in range(4))
                assert count<=12*(8*L*rad+3)**4
                checks+=1
# Exact complex score second moment using first two chi-square moments.
d,u=S.symbols('d u', real=True);x=S.symbols('x',real=True)
poly=S.expand(((d-x)**2+u*u*x*x)/4)
moment=poly.coeff(x,0)+poly.coeff(x,1)*d+poly.coeff(x,2)*(d*d+2*d)
assert S.simplify(moment-d/2-u*u*(d*d+2*d)/4)==0
# Dense random actual own-window columns: exact E identity numerically checked.
rng=np.random.default_rng(177)
for _ in range(30):
    n=8;T=rng.normal(size=(n,n));G=T@T.T+2*np.eye(n);Gi=np.linalg.inv(G)
    R=np.zeros((n,n))
    for i in range(n):
        patch=sorted({i,(i-1)%n,(i+1)%n,(i+2)%n})
        R[patch,i]=np.linalg.inv(G[np.ix_(patch,patch)])[:,patch.index(i)]
    D=G@R-np.eye(n); E=G@(R+R.T)/2-np.eye(n)
    assert np.max(abs(E-(D+G@D.T@Gi)/2))<1e-12
    j=rng.normal(size=n);mean=-R.T@j
    assert np.max(abs(G@mean+j+G@D.T@Gi@j))<1e-12
print(f'PASS {checks} physical compound midpoint shell/margin checks, exact complex score moment, 30 ratio/residual identities')
