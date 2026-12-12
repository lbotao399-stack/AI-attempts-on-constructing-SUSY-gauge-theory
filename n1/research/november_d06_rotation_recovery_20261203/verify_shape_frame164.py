#!/usr/bin/env python3
"""Exact correlated Gaussian weighted-divergence fixture for the R164 argument."""
import sympy as S
from functools import lru_cache
from itertools import product

x, y = S.symbols("x y")
z = S.Matrix([x,y])
count = 0
for rr in (-2,-1,0,1,2):
    A=S.Matrix([[3,rr],[rr,4]])
    C=A.inv()
    @lru_cache(None)
    def wick(i,j):
        if i<0 or j<0: return S.Integer(0)
        if i+j==0: return S.Integer(1)
        if (i+j)%2: return S.Integer(0)
        if i: return C[0,0]*(i-1)*wick(i-2,j)+C[0,1]*j*wick(i-1,j-1)
        return C[1,1]*(j-1)*wick(0,j-2)
    def E(f):
        return S.expand(sum(c*wick(i,j) for (i,j),c in S.Poly(f,x,y).terms()))
    for c1,c2 in product(range(-2,3),repeat=2):
        X=S.Matrix([c1*(1+x*x),c2*(1+y*y)])
        dX=X.jacobian(z)
        score=S.trace(dX)-(A*z).dot(X)
        rhs=E(S.trace(dX*dX)+X.dot(A*X))
        assert E(score)==0 and E(score**2)==rhs
        for a,b in [(1,0),(0,1),(2,-1)]:
            f=a*x**3+b*y**3
            assert E(f*score)==-E(S.Matrix([S.diff(f,x),S.diff(f,y)]).dot(X))
            count+=1
assert count==375
q=S.Rational
assert -q(2,5)+q(4,3)==q(14,15)
assert -q(2,5)+q(4,3)/2==q(4,15)
assert -q(2,5)+q(41,30)/2==q(17,60)
print("R164 exact shape checks: 125 correlated divergence norms, 375 mixed integration-by-parts identities, physical exponents PASS")
