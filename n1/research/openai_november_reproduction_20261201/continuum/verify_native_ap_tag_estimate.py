#!/usr/bin/env python3
"""Finite pressure and probability algebra for the native fractional tag estimate."""
import sympy as s
from fractions import Fraction as Q
from random import Random
r=Random(2112)
tests=0
for size in (2,3,4):
    for n in (2,3,4,5):
        for trial in range(7):
            D=s.diag(*[Q(1,a+1) for a in range(size)])
            B=s.Matrix(size,size,[r.randrange(-3,4) for _ in range(size**2)])
            A=B*B.T+s.eye(size)
            z=lambda k:s.trace((D**k*A*D**k)**n)
            assert z(2)**2<=z(1)*z(3)
            tests+=1
# Fixed widening window and tag threshold tradeoff.
a,b=Q(1,7),Q(7,4)
assert a+b-2==-Q(3,28)
assert Q(3,2)*a-b/6==-Q(13,168)
assert Q(3,2)*a-1==-Q(11,14)
assert (Q(3,2)-2)*a==-Q(1,14)
tests+=4
print(f"PASS: {tests} exact native pressure and tag scaling checks")
