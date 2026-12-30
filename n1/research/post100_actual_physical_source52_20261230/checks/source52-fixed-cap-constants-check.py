"""Exact rational outward bounds for fixed native admission-cap threshold."""
from fractions import Fraction as F
def r(s): return F(str(s))
d=F(1,60)
# Bound roots by squaring exact rational endpoints.
cl=r("0.99996527")
assert cl*cl<1-d*d/4
e=3*d/(2*cl)+(1+d/(2*cl))*3*d/4
k=(1+d/(2*cl))/4
v=4*d+k*6*d*d
E,K,V=map(r,["0.037606","0.252084","0.067088"])
assert e<E and k<K and v<V
rad=1-16*E-V-12*d
rootlo=r("0.36222")
assert rootlo*rootlo<rad
L=r("0.53890")
assert 1/(1+rootlo)**2<L
A,B=map(r,["0.020085","0.001667"])
assert (3*d*d/cl)*(24+6*d)<A and 6*d*d/cl<B
kap,mu,ke=map(r,["0.9198","1.0588","0.2530"])
assert 1-E-L*(1+F(8,5))*16*E*E-L*A>kap
assert 1+L*(1+F(5,8))*V<mu
assert mu*K+L*B<mu*ke
# pi bounds, known rational decimal interval (can obtain from Machin formula below)
def atan_bounds(x,N):
 s=sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(N)),F(0))
 e=x**(2*N+1)/F(2*N+1)
 return (s-e,s) if N%2 else (s,s+e)
a0,a1=atan_bounds(F(1,5),22);b0,b1=atan_bounds(F(1,239),10)
p0,p1=16*a0-4*b1,16*a1-4*b0
pi_lo=r("3.141592653589793238462643383279");pi_hi=r("3.141592653589793238462643383280")
assert pi_lo<p0<p1<pi_hi
s6lo=r("2.44948974");s6hi=r("2.44948975");s163hi=r("2.30940108")
assert s6lo*s6lo<6<s6hi*s6hi and s163hi*s163hi>F(16,3)
C=r("0.097463");c=r("0.232013");U=r("0.071034");Z=r("2.467067")
assert 3/(4*pi_lo*s6lo)<C
assert F(1,4)-1/pi_hi**2+F(1,12)<c
assert mu*(4*d+6*ke*d*d)<U
assert mu*(s163hi+2*ke*s6hi*d)<Z
lower=(2*(kap-c*U)/(C*Z))**2/8
upper=32*pi_hi**2/45
assert lower>r("7.0568") and upper<r("7.019")
assert lower-r("0.01")>r("7.035")>upper
print("PASS exact rational bounds: kappa >= .9198; mu <= 1.0588; k_eff <= .2530")
print("strict energy lower >",float(lower),"; strong threshold <",float(upper),"; margin after .01 loss >",float(lower-r("0.01")-r("7.035")))
