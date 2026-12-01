"""Exact normalization, derivative multipliers and Gaussian action budgets."""
from fractions import Fraction as Q
from math import isqrt
N=42; V=N**4; d=9*(V-1); Rc=Q(1,10**11); r=Rc/4
assert 4*Q(1,2)**3==Q(1,2)
assert Q(1,2)*4*(4*6)==48
assert 48*Q(1,2)==24 and 48*Q(1,6)==8
H=Q(4,441)
eta=1764*Rc
assert (24*r+8*r)/(H/2)==eta
assert r*r/6<eta and 0<eta<1
lam=1-eta; h=lam*H; b=isqrt(d+2)+1
assert b==5292 and b*b>d+2 and h<1
assert ((d+7)//2)*eta<Q(1,4)
price=Q(4,3)*(r*r/lam+2/(lam*lam*V)+24*r*d/h+2*r*r*d*b/(h*h))
assert Q(247,1000)<price<Q(1,4)
for sqrtg in (r,r/2,r/10):
    g=sqrtg*sqrtg
    assert (r*r-g)/2<r*r/2
    assert (1-(g/(r*r))**2)/4<Q(1,4)
print("PASS: exact all-link third derivative constant 48, mixed transverse 24/8, N42 common Gaussian reserve and absolute unlogged action price <1/4")
