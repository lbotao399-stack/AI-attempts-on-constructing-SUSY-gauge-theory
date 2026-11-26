"""Rational staple misalignment fixture and robust-region scale."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext

# Five central staples and a sixth exactly unit noncentral staple.
h=(F(999999,1000001),F(2000,1000001))
assert h[0]**2+h[1]**2==1
S=(5+h[0],h[1])
S2=S[0]**2+S[1]**2
h_dot_S=h[0]*S[0]+h[1]*S[1]
assert S2>F(599999,100000)**2
# Exact alignment cosine falls short of 1 by more than 10^-7
# despite ||S|| > 5.99999; comparison uses positive square roots.
assert h_dot_S>0 and h_dot_S**2<(1-F(1,10**7))**2*S2
print("exact rational fixture ||S||>5.99999 yet selected staple has 1-cos(angle)>1e-7")

with localcontext() as c:
    c.prec=85
    pi=D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
    C=3*D("0.5").exp()*pi**D("5.5")/16
    p=(D(4)*6545663)**-6
    x=D("2.668113e-7")/2
    u=(1-x*x).sqrt()
    v=((1+u)/2).sqrt()
    eta=x*x/(2*(1+u)*(1+v))  # 1-cos(asin(x)/2) without cancellation.
    assert abs(eta-(1-v))<D("1e-82")
    beta=2*(2*C/p).ln()/((6-eta)*eta)
    eps_cap=(p-p/2)/(1-p/2)
    print("angular deficit eta:", format(eta,'.15E'))
    print("radial tail C:",format(C,'.15E'))
    print("beta for good-exterior conditional bad <=p/2:",format(beta,'.15E'))
    print("allowed bad-history exceptional probability:",format(eps_cap,'.15E'))
