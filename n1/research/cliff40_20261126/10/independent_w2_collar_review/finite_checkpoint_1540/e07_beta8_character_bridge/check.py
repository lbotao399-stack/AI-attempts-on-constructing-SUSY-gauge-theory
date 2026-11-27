from fractions import Fraction as F
from math import factorial
import json
def bess(m):
    K=64
    t=F(4**m,factorial(m)); s=t
    for k in range(1,K+1):
        t*= F(16,k*(m+k)); s+=t
    r=F(16,(K+1)*(m+K+1))
    assert 0<r<1
    return s,s+t*r/(1-r)
d0,d1=bess(1)
def q(n):
    l,h=bess(n+1);return l/d1,h/d0
def outward(r,places=24):
    p=10**places; l,h=r
    low=(l*p).numerator//(l*p).denominator
    hi=-((-h*p).numerator//(-h*p).denominator)
    return [f'{low//p}.{low%p:0{places}d}',f'{hi//p}.{hi%p:0{places}d}']
a,b=q(1);c,d=q(2)
assert 0<c<d<a<b<1
M=F(486); flat=(M*a**12,M*b**12);one=(a**12*(M-3*d/4),b**12*(M-3*c/4))
assert flat[0]>one[1]
tail={str(J):outward(q(J+1),65) for J in (4,8,12,20,40)}
print(json.dumps(dict(status='PASS',q1=outward((a,b)),q2=outward((c,d)),flat=outward(flat),single_original_plaquette=outward(one),q_tail=tail),indent=2))
