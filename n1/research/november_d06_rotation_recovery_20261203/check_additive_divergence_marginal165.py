#!/usr/bin/env python3
"""Exact finite Gaussian polynomial replay of divergence algebra, not a Wilson law test."""
from functools import lru_cache
from itertools import product
import sympy as s
x, y = s.symbols("x y")
v = s.Matrix([x, y])
checked = 0
for r in (-2,-1,0,1,2):
    J = s.Matrix([[3,r],[r,4]])
    C = J.inv()
    M = s.diag(1/C[0,0],1/C[1,1])
    @lru_cache(None)
    def wick(i,j):
        if i<0 or j<0: return s.Integer(0)
        if not i and not j: return s.Integer(1)
        if (i+j)%2: return s.Integer(0)
        if i: return (i-1)*C[0,0]*wick(i-2,j)+j*C[0,1]*wick(i-1,j-1)
        return (j-1)*C[1,1]*wick(0,j-2)
    def E(t):
        return s.expand(sum(c*wick(i,j) for (i,j),c in s.Poly(t,x,y).terms()))
    for a,b,c,d in product((-1,0,1),repeat=4):
        f1=a*x+b*(x*x-C[0,0])
        f2=c*y+d*(y*y-C[1,1])
        X=s.Matrix([-C[0,0]*(a+b*x),-C[1,1]*(c+d*y)])
        H=X.jacobian(v)
        F=f1+f2
        rows=(M-J)*v
        R1,R2=rows[0]*X[0],rows[1]*X[1]
        R=R1+R2
        D=s.trace(H)-(J*v).dot(X)
        S=E(f1**2+f2**2)
        delta=E(X.dot((J-M)*X))
        assert s.expand(D-F-R)==0
        assert E(R)==0
        assert E(D**2)==S+delta
        assert E(F*D)==S
        assert E(F**2)==S+E(R**2)-delta
        assert E(f1*f2)==E(R1*R2+s.diff(R1,y)*X[1])
        checked+=1
assert checked==405
print("R165 additive independent audit: 405 exact Gaussian-polynomial marginal divergence, quadratic, and paired-block identities PASS")
