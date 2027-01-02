"""Exact rational independent diagnostics for original selected word envelope.
A diagnostic, not strict Lean or a multiscale source bound."""
from fractions import Fraction as Q
from math import factorial
from random import Random
from functools import reduce
from operator import mul
R=Random(20270102)
def prod(xs): return reduce(mul,xs,Q(1))
def den(ds): return prod(sum(ds[i:])+len(ds)-i for i in range(len(ds)))
def coef():
    x=Q(R.randrange(-9,10),R.randrange(1,8)); p=abs(x)+Q(R.randrange(5),R.randrange(1,8))
    return x,p
def ad():
    d=R.randrange(5); cs=[coef() for _ in range(d)]
    # one literal selected ad branch, CAR∈{0,±1}, and slot endpoint 0/1
    x=R.randrange(2)*prod(v*R.choice([-1,0,1]) for v,_ in cs)/factorial(d)
    p=prod(p for _,p in cs)/factorial(d)
    assert abs(x)<=p
    return x,p,d
def dum():
    a,b=coef(),coef(); l,r=ad(),ad()
    return (a[0]-b[0])*l[0]*r[0],(a[1]+b[1])*l[1]*r[1],l[2]+r[2]
def word():
    ds=[dum() for _ in range(R.randrange(5))]
    d=den([x[2] for x in ds])
    assert d>=factorial(len(ds))
    return prod(x[0] for x in ds)/d,prod(x[1] for x in ds)/d
for _ in range(4000):
    bare,tail=word(),word(); cs=[ad() for _ in range(R.randrange(7))]
    # P4 whole charge selection is zero or identity, no pruning of path.
    v=R.randrange(2)*bare[0]*prod(x[0] for x in cs)*tail[0]
    p=bare[1]*prod(x[1] for x in cs)*tail[1]
    assert abs(v)<=p
print("4000 exact rational selected regional envelope checks PASS")
