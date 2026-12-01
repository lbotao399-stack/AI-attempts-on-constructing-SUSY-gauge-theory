"""Outward integer Riemann enclosure of the exact #53 4-d integral."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, prod
from collections import Counter

pilo=F(314159265358979323846,10**20)
pihi=pilo+F(1,10**20)
def atan_poly(x,k):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(k+1))
# Machin's identity and alternating remainders, independently verify pi bracket.
lo=16*atan_poly(F(1,5),17)-4*atan_poly(F(1,239),18)
hi=16*atan_poly(F(1,5),18)-4*atan_poly(F(1,239),17)
assert pilo < lo < hi < pihi
Q=2**48
n=24

def cos_poly(x,k):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(k+1))
def floor(f): return f.numerator//f.denominator
def ceil(f): return -floor(-f)
# On [0,pi], terms after j=1 decrease and even/odd Taylor truncations bracket cos;
# monotonicity applies to the actual angles j*pi/n. Endpoint exact.
Ylo=[]; Yhi=[]
for j in range(n+1):
    if j in (0,n):
        low=high=Q*(j!=0)*2
    else:
        low=floor(Q*(1-cos_poly(pilo*j/n,14)))
        high=ceil(Q*(1-cos_poly(pihi*j/n,15)))
    Ylo.append(low);Yhi.append(high)

def term(ys):
    w=sum(ys)
    d=2*w*Q+sum(2*a*b for i,a in enumerate(ys) for b in ys[i+1:])
    return F(4*Q,w)+F(16*Q**2,d)

lraw=uraw=0
for js in combinations_with_replacement(range(n),4):
    mult=24//prod(factorial(k) for k in Counter(js).values())
    lraw+=mult*floor(Q*term([Yhi[j+1] for j in js]))
    if any(js):
        uraw+=mult*ceil(Q*term([Ylo[j] for j in js]))
lower=F(lraw,Q*n**4)
upper=F(uraw,Q*n**4)+3*pihi**2/(2*n**2)
print('b_pole outward Riemann interval',float(lower),float(upper))
assert F(2361,1000) < lower
assert upper < F(2935,1000)
