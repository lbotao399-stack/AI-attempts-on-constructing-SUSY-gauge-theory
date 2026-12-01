"""Exact outward constants for central Haar replacement and cutoff accounting."""
from fractions import Fraction as Q
N=42; V=N**4; d=9*(V-1); Rc=Q(1,10**11); r=Rc/4
C=39045514125779280
e=C*(2*r)**2
assert e<Q(1,10**6)
H=Q(4,441)
lam=1-1764*Rc; h=lam*H
assert d/h < 56000**2
price=Q(4,3)*C/(1-e)*(r*r/2+2*r**3*56000+(d/h)*r**4/8)
assert Q(1,10**7) < price < Q(1,5_000_000)
ceil=(d+7)//2
assert ceil*(1-lam)<Q(1,4)
l_full=1-8820*Rc
assert (24*Rc+8*2*Rc)/(H/2)==8820*Rc
assert ceil*(1-l_full)/l_full<Q(5,4)
assert Q(11,4)*Q(4,3)<4
assert Q(24,V)<Q(1,100_000)
assert d/(l_full*H)*r*r<Q(2,10**14)
assert Q(8,3)**28>1/r
assert Q(4,3)**4*V**3/8==Q(32,81)*V**3
assert 8*6*2==96 and Q(96,4)==24
print("PASS: N42 unlogged Haar replacement <2e-7, original-chart outer/core and normal-tail budgets, exact angular cutoff constants")
