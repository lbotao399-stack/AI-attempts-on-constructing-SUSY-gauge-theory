#!/usr/bin/env python3
"""Exact rational interface tests; no interacting integral is evaluated."""
from fractions import Fraction as F
from itertools import product
import json

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi
    def __add__(self, other):
        return I(self.lo+other.lo, self.hi+other.hi)
    def __neg__(self):
        return I(-self.hi, -self.lo)
    def __sub__(self, other):
        return self+-other
    def __mul__(self, other):
        p=[a*b for a,b in product((self.lo,self.hi),(other.lo,other.hi))]
        return I(min(p),max(p))
    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ValueError('uncertified signed denominator')
        return self*I(1/other.hi,1/other.lo)
    def contains(self, x):
        return self.lo <= x <= self.hi
    def pair(self):
        return [str(self.lo),str(self.hi)]

counts={}
# Radius budget: exact concave maximum criterion cross-check, no sqrt rounding.
n=0
for a,b,c,rho,zL,R in product([F(0),F(1,20)], [F(0),F(1),F(3)],
                             [F(0),F(1,2),F(2)], [F(0),F(1,10)],
                             [F(1),F(3)], [F(1,20),F(1,2),F(2)]):
    h,q=rho+a,zL-b
    G=lambda r:q*r-c*r*r-h
    if c==0:
        analytic=q>0 and q*R>h
        maximum=max(G(0),G(R))
    else:
        vertex=max(F(0),min(R,q/(2*c)))
        maximum=G(vertex)
        D=q*q-4*c*h
        # Exact R>rminus: to left of vertex use G(R)>0;
        # at/right of vertex, D>0 is sufficient.
        analytic=q>0 and D>0 and (2*c*R>=q or G(R)>0)
    assert analytic == (maximum>0)
    n+=1
counts['radius_budget_cases']=n
# Strict feedback failure at all radii follows q=0,c=0,h>0.
assert all(F(3)*r-(F(1,100)+F(3)*r)<0 for r in [F(1,100),F(1),F(10)])
# Factor-two choice fails cap while a smaller strict radius succeeds.
h,zL,R=F(1,100),F(3),F(1,200)
r=F(1,250)
assert zL*r>h and r<=R and 2*h/zL>R
# Quadratic D=0 gives only tangency, never strict gate.
assert F(2)**2-4*F(1)*F(1)==0
assert all(2*r-r*r-1<=0 for r in [F(i,10) for i in range(31)])
counts['radius_negative_controls']=3

L=[I(3),I(5),I(3)]
Z=[I(F(9,10),F(11,10)),I(F(4,5),F(6,5)),I(F(19,20),F(21,20))]
E=[I(-F(1,100),F(1,200)),I(-F(1,300),F(1,100)),I(-F(1,500),F(1,400))]
initial=I(-F(1,40),F(1,40))
back=[initial]
for l,z,e in zip(L,Z,E):
    back.append((back[-1]-e)/(l*z))
# Check every endpoint realization independently using exact recurrence.
n=0
for u0 in (initial.lo,initial.hi):
 for zs in product(*[(z.lo,z.hi) for z in Z]):
  for es in product(*[(e.lo,e.hi) for e in E]):
    mus=[u0]
    for k in range(3):
        mus.append((mus[-1]-es[k])/(L[k].lo*zs[k]))
        assert back[k+1].contains(mus[-1])
    pref=F(1); accum=F(0)
    for k in range(3):
        accum+=pref*es[k]
        pref*=L[k].lo*zs[k]
    assert pref*mus[-1]+accum==u0
    n+=1
counts['propagation_endpoint_histories']=n
# Normalization and physical error use original N, not depth.
for N in [6,12,30,300,3000]:
    assert N*F(1,N)==1
    radius=F(1,N)
    W=I(-radius,radius)+I(F(2,N))
    assert W.lo>0
    assert (I(N)*W).lo==1
counts['original_scale_no_root_controls']=5
# Signed source quotient enclosures. All six are synthetic fixtures.
s1,s2,t1,t2,c1,c2=I(-F(1,10),F(1,10)),I(F(9,10),F(11,10)),I(1),I(2),I(1),I(0)
delta=c1*t2-c2*t1
P=s2*t1-s1*t2
W=P/delta
assert delta.pair()==['2','2'] and W.pair()==['7/20','13/20']
try:
    P/I(-1,1)
    raise AssertionError('unsigned denominator accepted')
except ValueError:
    pass
counts['signed_source_controls']=2
# Transversality plus exact change of coupling units.
A,H,D,Eder=I(2,3),I(-F(1,4),F(1,4)),I(F(3,4),F(5,4)),I(-F(1,2),F(1,2))
S=D-(H/A)*Eder
assert S.pair()==['11/16','21/16']
# Under B=4b, derivatives with respect to b multiply by four.
assert (D-(H/(I(4)*A))*(I(4)*Eder)).pair()==S.pair()
# Unit fixed-bare slope fails on C=B+2m, W=m+B-1/2.
assert (I(1)-(I(2)/I(1))*I(1)).pair()==['-1','-1']
counts['schur_and_units_controls']=3
print(json.dumps({'status':'PASS','scope':'exact rational abstract fixtures only',
                  'checks':counts,'backward_intervals':[x.pair() for x in back],
                  'signed_W_interval':W.pair(),'schur_interval':S.pair()},indent=2))
