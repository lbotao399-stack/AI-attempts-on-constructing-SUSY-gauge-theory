#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sympy as s

shift = 0
for g in [F(k,100) for k in range(51)]:
    assert (F(3,4)*g/4-g*g/8)/2>=g/16
    shift += 1
# Both shifted maps preserve uniform base and land in high set.
# Original low site (index 0) maps to 1 and -1, both high.
mass = 0
for ws in product(range(1,5),repeat=5):
    p=[F(w,sum(ws)) for w in ws]
    for c in [F(1,4),F(1,2),F(1)]:
        high=p[1]+p[4]
        clean=high+p[0]
        if p[1]+p[4]>=2*c*p[0]:
            assert high>=c/(1+c)*clean
            mass += 1
# Normalization of a bounded positive density factor: ratio stays in the
# square of the interval, exactly, with arbitrary nonuniform base weights.
ratios=0
for ws in product(range(1,4),repeat=4):
    q=[F(w,sum(ws)) for w in ws]
    for rs in product((F(1,2),F(1),F(2)),repeat=4):
        z=sum(a*b for a,b in zip(q,rs))
        assert all(F(1,4)<=a/z<=4 for a in rs)
        ratios+=1
# Reference Gaussian covariance identities with real positive banded
# Kirchhoff-like K. This finite fixture is not physical gauge Hessian.
gauss=0
for n in range(2,8):
    K=s.eye(n)*3
    for i in range(n-1): K[i,i+1]=K[i+1,i]=-s.Rational(1,2)
    Ki=K.inv()
    # 2I <= K <= 4I by row sum. Check local contraction and support decay.
    for i in range(n):
        for j in range(n):
            assert abs(Ki[i,j])<=s.Rational(1,2)*s.Rational(1,2)**abs(i-j)
            gauss+=1
    for i in range(n):
        B=s.zeros(3,n)
        for j in range(3): B[j,(i+j)%n]=s.Rational(1,2)
        assert s.trace(B*Ki*B.T)>=s.trace(B*B.T)/4
        gauss+=1
assert F(1)-3*F(2,5)==F(-1,5)
assert F(1,2)-2*F(2,5)==F(-3,10)
assert F(1,2)-F(2,5)==F(1,10)
assert F(-3,10)+F(1,10)==-F(1,5)
assert -F(2,5)+2*F(1,10)==-F(1,5)
print(f'PASS {shift} shift constants; {mass} exact two-shift masses; {ratios} normalized density ratios; {gauss} finite Gaussian covariance/locality fixtures; exponent controls')
