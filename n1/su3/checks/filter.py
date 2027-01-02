"""Regression checks for the positive-frequency filter, the two derivatives and stress signs."""
from math import sqrt, cos, cosh, log, sinh, sin
from itertools import product
import numpy as np
from low import t, C, G, E, D, eye, close

for r,p in product([3,11,37,1024],[2,3.5,5]):
    q=p+5
    d=r**-q
    b=2*q*log(r)
    m=b*b/d
    for x in [0, 1e-6, 0.5, 0.99, 1-1e-9, 1, 1+1e-9, 1.01, 2, 11, 1000]:
        y=b*sqrt(abs(1-x))
        a=(cosh(y) if x<=1 else cos(y))/cosh(b)
        u=1 if not y else (sinh(y) if x<1 else sin(y))/y
        deriv=-m*u/(2*cosh(b))
        if x==0:
            assert a==1
        if x<=1:
            assert abs(a)<=1 and abs(deriv)<=m/2
        if x>=1:
            assert abs(a)<=2*d*d*(1+1e-12)
            assert abs(deriv)<=m*d*d*(1+1e-12)
    # Both vacuum powers and the shell derivative, stripping fixed constants.
    for kappa in (2,3):
        assert r**3*(d**(kappa/2)+d*d)<=2*r**(-p-2)
        assert r**2*(d**(kappa/2)+d*d)<=2*r**(-p-3)
    assert r**3*d*d*m <= b*b*r**(-p-2)*(1+1e-12)

s=(C@G[3])[:2,2:]
sig=1j*t[:3]@s.T
close(t[3]@s.T,eye(2))
close(sig,sig.swapaxes(1,2).conj())
close(sig[0]@sig[1],1j*sig[2])
for i,j in product(range(3),repeat=2):
    close(sig[i]@sig[j]+sig[j]@sig[i],2*(i==j)*eye(2))

# Independent tensor basis with t^4 S^t=1 and i t^j S^t=sigma_j.
for i in range(4):
    energy=int(i==3)
    momentum=np.array([int(i==j) for j in range(3)])
    z=-energy*t[3]-1j*np.einsum('j,jab->ab',momentum,t[:3])
    z*=4
    close(-(z@s.T)/2,2*(energy*eye(2)+np.einsum('j,jab->ab',momentum,sig)))
    close(np.einsum('jab,ab->j',t.conj(),z)/8,
          np.r_[-1j*momentum,-energy])

for v,e in [(t,E),(t.swapaxes(1,2),D)]:
    # Project both equal-chirality actions onto the fourth current component.
    # All four currents against all four derivatives give a two-form.
    f=np.einsum('mbc,ab,ngc->mnag',v.conj()/2,e,v)
    f+=f.swapaxes(2,3).copy()
    close(f+f.swapaxes(0,1),0)
    close(f[3,3],0)
    assert np.linalg.matrix_rank(f[3,:3].reshape(3,-1))==3
print("12 profile regimes and both stress and surface projections passed")
