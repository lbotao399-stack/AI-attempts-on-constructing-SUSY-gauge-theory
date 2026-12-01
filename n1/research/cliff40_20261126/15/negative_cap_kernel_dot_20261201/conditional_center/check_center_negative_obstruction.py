"""Exact complete-center conditional row estimates at the compact N=36 pins."""
from fractions import Fraction as Q
N=36
t=12
b=Q(2591,2592)
threshold=Q(1,32000)
# All fixed plaquette scalar parts are ≥7/8, so relative penalty ≤N^-7.
# Fibers are constant-size and a singleton syndrome violates cube parity.
rho=Q(6,N**3)
bad=rho**2/(2*(1-rho))
assert bad < Q(1,10**8)
# Two histories are integrated separately. Each single amplitude in this
# fixture has |row| ≤4*(N/2) sin^2(theta) by spatial HS averaging.
e=Q(4*N)*bad
assert e < Q(1,800000)
A={t-1:Q(-5,9),t:Q(-1,3),t+1:Q(-1,9)}
C={}
for l in A:
    f=-2*A[l]*b**(l-1)/(1+b**N)
    h=-2*A[l]*b**(N-l-1)/(1+b**N)
    C[l]=(f-h,f+h) # first readout's overall sign can be reversed consistently
x0,y0=C[t]
xm,ym=C[t-1]
xp,yp=C[t+1]
g=(ym-yp)/2
d=(xp-xm)/2
W=y0*g+x0*d
J=(yp**2-xp**2-ym**2+xm**2)/4
assert W>0 and g>0 and y0>0
assert -J/W - b == 2*b/(1+b*b)-b
# Difference and sum of two independent readout products; no shared
# center variables in the products. Work in sin(theta)^2 units.
def product_radius(a,b):
    return e*(abs(a)+abs(b))+e**2
rW=product_radius(y0,g)+product_radius(x0,d)
rJ=sum(product_radius(z,z) for z in (ym,xm,yp,xp))/4
margin=-J-(b+threshold)*W
assert margin > rJ+(b+threshold)*rW
assert y0-e>0 and g-e>0 and W-rW>0
slack=margin-rJ-(b+threshold)*rW
assert slack>Q(1,100000)
print("complete center conditional estimate passed; exact bad < 1e-8, scaled row radius < 1/800000, and independent two-history lower slack > 1/100000")
