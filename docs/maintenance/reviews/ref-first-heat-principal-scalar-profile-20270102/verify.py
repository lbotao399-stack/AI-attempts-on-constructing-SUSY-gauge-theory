# Exact determinant factor and normalized marginal on complex trial;
# numerical integrations are diagnostics, not proofs of the tail bounds.
import numpy as np
from scipy.integrate import quad
from itertools import product
for beta in [1+.1j,2-.3j,3+.2j]:
    for v in [.5,1.,2.]:
        fac=np.sqrt(beta/(2*np.pi*v))
        f=lambda z:fac*np.exp(-beta*z*z/(2*v))
        for radius in [2,3,4]:
            integ=lambda fun,a,b:quad(lambda z:fun(z).real,a,b,epsabs=1e-11)[0]+1j*quad(lambda z:fun(z).imag,a,b,epsabs=1e-11)[0]
            full=integ(f,-np.inf,np.inf)
            cut=integ(f,-radius,radius)
            realtail=quad(lambda z:np.sqrt(beta.real/(2*np.pi*v))*np.exp(-beta.real*z*z/(2*v)),radius,np.inf)[0]*2
            assert abs(full-1)<1e-10
            assert abs(1-cut)<=np.sqrt(abs(beta)/beta.real)*realtail+1e-10
# Unequal true profile integrals and complete signed cancellation.
from fractions import Fraction as F
for p,q,r in product(range(1,8),repeat=3):
    c=[F(p),F(q),F(-p-q)]
    N=[F(1)-F(p,100),F(1)-F(q,100),F(1)-F(r,100)]
    assert sum(c)==0
    assert abs(sum(x*y for x,y in zip(c,N)))<=max(abs(y-1) for y in N)*sum(abs(x) for x in c)
print("PASS: 27 complex Gaussian tail diagnostics and 343 exact unequal-profile signed cancellations")
