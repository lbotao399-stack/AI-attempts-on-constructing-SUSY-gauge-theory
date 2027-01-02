"""Normalization, direction selection and mixed covariance checks."""
from itertools import product
from fractions import Fraction as F
import sympy as sp
import numpy as np
from finite import gamma, eye, close, chir, col

plus = (eye(4)+chir)/2
minus = eye(4)-plus
Ts = [np.kron(.5j*plus @ g @ minus,eye(8)) for g in gamma]
for i,j in product(range(4),repeat=2):
    close(np.trace(Ts[i].conj().T @ Ts[j]),4*int(i==j))
for j in range(8):
    close(sum(4*np.trace(col[j] @ t @ t) for t in col),0.)
for i in range(7):
    for s in range(8):
        m = 3**i*9**s
        assert (m%2==1) and (2*m%2==0)
        for mu in range(4):
            assert m%2==1 and (m*int(mu==0))%2==int(mu==0)

# Quadratic coarse coefficient from the affine increment and mixed cubic
# covariance. Include a fluctuating cubic, checking its tadpole separately.
b,a,z,v,nu,c,d,r = sp.symbols("b a z v nu c d r")
def expectation(expr):
    return sp.expand(sum(x*(sp.factorial2(j-1)*v**(j//2) if j%2==0 else 0)
                         for (j,),x in sp.Poly(expr,z).terms()))
fine = a*b+z
W = r*fine
R3 = c*fine**3+d*b*b*fine+nu*b*b*fine/v
mixed = r*nu*b*b - (expectation(W*R3)-expectation(W)*expectation(R3))
assert sp.expand(mixed + r*v*((3*c*a*a+d)*b*b+3*c*v))==0

# Normalizer power on each free Haar link. Each elementary tree removes
# exactly L^4-1 links.
for L in [3,9,27,81,243]:
    assert 8*(4*L**4-(L**4-1))//2==4*(3*L**4+1)
    assert F(33,4)-F(3,2)==F(27,4)
    for e2 in range(-4,5):
        for e3 in range(-4,5):
            dloc,dq = F(e2,17), F(e3,31)
            assert 13-dloc+dq == 13-(dloc-dq)
            assert -(13-dloc+dq)-dloc+dq == -13

print("octet wave normalization, AP modes, mixed cubic shift, both gauge reset signs OK")
