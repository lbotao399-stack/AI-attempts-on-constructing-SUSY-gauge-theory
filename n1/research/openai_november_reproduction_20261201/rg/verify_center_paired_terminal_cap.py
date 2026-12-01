#!/usr/bin/env python3
"""Exact reversible center-fiber and normalized mixed-score algebra."""
from itertools import product
import sympy as s

a,b,z1,z2,z12,k=s.symbols('a b z1 z2 z12 k',positive=True)
# At one folded location the two unnormalized branch derivatives
# have first scores ±z_i and bare mixed scores ±z12.
S=(a-b)/(a+b)
mixed=(z12*(a-b)+(a+b)*z1*z2)/(a+b)-S*S*z1*z2
assert s.simplify(mixed-S*z12-4*a*b/(a+b)**2*z1*z2)==0

t1,t2,h=s.symbols('t1 t2 h')
tests=1
# Truncated mixed coefficient of exp(±(z1*t1+z2*t2+z12*t1*t2)).
for weights in product((1,2,5),repeat=3):
    cells=[]
    for (t,w3),w in zip(((s.Rational(3,5),s.Rational(4,5)),
                        (s.Rational(12,13),s.Rational(5,13)),(s.Integer(1),s.Integer(0))),weights):
        for axis in (w3,-w3,0,0,0,0):
            for sig in (-1,1):
                bare_score=sig*k*axis
                bare_mixed=-sig*k*t
                # Give signs different base weights, retaining tilted fibers.
                wt=s.Integer(w*(1+(sig==1)))
                cells.append((wt,4*t*t-1,bare_score,bare_mixed))
    den=sum(w*(1+q*h+(q*q+c)*h*h/2) for w,f,q,c in cells)
    num=sum(w*f*(1+q*h+(q*q+c)*h*h/2) for w,f,q,c in cells)
    out=s.series(num/den,h,0,3).removeO().expand()
    ave=lambda F:sum(w*F(f,q,c) for w,f,q,c in cells)/den.subs(h,0)
    mean_f=ave(lambda f,q,c:f)
    mean_q=ave(lambda f,q,c:q)
    cov_fc=ave(lambda f,q,c:(f-mean_f)*c)
    cum_fqq=ave(lambda f,q,c:(f-mean_f)*(q-mean_q)**2)
    assert out.coeff(h,1)==0
    assert s.expand(2*out.coeff(h,2)-cov_fc-cum_fqq)==0
    tests+=2

# Gamma(3/2,1) moments in the favorable cap limit and the
# contrast with the boundary Exp(1) law.
for shape,target in ((s.Rational(3,2),-8),(s.Integer(1),-s.Rational(16,3))):
    moment=lambda m:s.rf(shape,m)
    var=moment(2)-moment(1)**2
    assert -s.Rational(16,3)*var==target
    tests+=1

print(f"PASS: {tests} exact center-fiber and normalized mixed cap checks")
