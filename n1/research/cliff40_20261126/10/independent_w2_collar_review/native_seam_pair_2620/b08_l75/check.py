import json
from fractions import Fraction as F
from math import factorial,sqrt
V=36**4; M=6*V; B=2**40*(1200*V+1)
U=7884864
assert 2808**2==U
target=F(25,10**9)
delta=target**2/(2*U)
def E(L):
 n=L+1
 assert 4*F(n+2,n*(n+1))<F(1,2)
 b=2**25*n*(n+1)**2*F(4**n,factorial(n+1))
 assert 4*M*b<F(1,2)
 return F(7,2)*32*M*B*b
rows={l:dict(delta_char=float(E(l)),leftover=float(delta-E(l))) for l in range(70,78)}
assert E(73)>delta>E(74)
assert E(75)<delta/20
# Allocate one target with exact projected 36-word receiver.
e=F(1,10**12); a=F(5,10**12)
assert (a+e)**2+E(75)<delta
# normalized KMS band residual for geometric inverse pair, r>=1/4 only.
r=F(1,4)
err=lambda k: F(3,2)*(1-r)**(k+1)*2809/r
k=next(k for k in range(300) if err(k)<F(1,5*10**12))
print(json.dumps(dict(delta_hi_required=float(delta),character_rows=rows,
 L75_projected_delta_hi=float((a+e)**2+E(75)),L75_projected_mixed_derivative_hi=sqrt(float(2*U*((a+e)**2+E(75)))),
 r=str(r),inverse_degree=k,inverse_action_residual_upper=float(err(k)),
 native_tail_or_action_measured=False),indent=2))
