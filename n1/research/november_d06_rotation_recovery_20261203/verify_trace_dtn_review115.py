#!/usr/bin/env python3
"""Independent finite arithmetic checks of R115 DtN localization, not a PDE proof."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb

# On R^4 spherical degree l the radial differential operator is
# D_l = d² + (3/r)d - l(l+2)/r². A term r^(l+2k)
# has coefficient 4 k(l+k+1) at r^(l+2k-2).
radial=0
for l in range(16):
    for k in range(1,17):
        a=F(1,2**(l+1+2*k)*factorial(k)*factorial(l+1+k))
        prev=F(1,2**(l+1+2*(k-1))*factorial(k-1)*factorial(l+k))
        p=l+2*k
        assert (p*(p-1)+3*p-l*(l+2))*a==prev
        radial+=1

# Exact Poisson distance identity, using an independent rational parametrization
# of boundary chord c=U·V in a 2D rational circle embedded in R^4.
distance=0
for r,s,n in product(map(F,(1,2,3,10)),map(F,range(1,10)),range(-13,14)):
    s=r*s/20
    t=F(n,7)
    c=(1-t*t)/(1+t*t)
    v=2*t/(1+t*t)
    assert c*c+v*v==1
    d2=r*r*((1-c)**2+v*v)
    lhs=(r-s-r*c)**2+r*r*v*v
    rhs=s*s+(1-s/r)*d2
    assert lhs==rhs and lhs>=d2/2
    distance+=1

# Inward normal quotient of exterior-tangent barrier:
# 2(1-r²/(r+s)²)/s = 2(2r+s)/(r+s)² <= 4/r.
barrier=0
for r,s in product([F(1,8),F(1,19),F(1,31),F(3,8)], [F(k,1000) for k in range(1,100)]):
    q=2*(1-r*r/(r+s)**2)/s
    assert q==2*(2*r+s)/(r+s)**2 and 0<=q<=4/r
    barrier+=1

# For polynomial trajectories p(x)=x^n, independent exact evaluation of the
# paired second difference against the triangular kernel by monomial integrals.
# Integral_-theta^theta (theta-|r|) r^j dr = 0 for odd j,
# and 2 theta^(j+2)/[(j+1)(j+2)] for even j.
paired=0
for n,x,h in product(range(2,20),[F(-5,7),F(0),F(2,3),F(11,8)],[F(1,20),F(2,11),F(2,5)]):
    direct=(x+h)**n+(x-h)**n-2*x**n
    integr=F()
    for j in range(n-1):
        if j%2==0:
            integr+=n*(n-1)*comb(n-2,j)*x**(n-2-j)*2*h**(j+2)/((j+1)*(j+2))
    assert direct==integr
    paired+=1

s0=F(49,50)
# The kernel/thermal ratio competition follows even from the coarser chord
# floor 1-theta^2/24 and upper B <= (1+1/s0)theta^2.
near_margin=s0*(1-F(2,5)**2/24)-(1+1/s0)*F(2,5)
far_margin=2*s0*(F(1,5)-F(1,5)**3/6)-F(19,50)
assert near_margin>F(3,20)
assert far_margin>0
assert 2*F(19,50)*4-F(3)==F(1,25)

# Young square independently checked by completing the square for a^2=2I:
# s I + t²/(2s)-a t = (s a-t)²/(2s).
young=0
for a,t,q in product([F(k,10) for k in range(21)],[F(k,13) for k in range(-13,14)],[s0,F(1,3),F(3,4)]):
    lhs=q*a*a/2+t*t/(2*q)-a*t
    assert lhs==(q*a-t)**2/(2*q)>=0
    young+=1
print(f"PASS independent radial Bessel ODE {radial}, Poisson distance {distance}, tangent quotient {barrier}, paired difference {paired}, Young {young}; near margin {near_margin}, far margin {far_margin}, calendar surplus 1/25")
