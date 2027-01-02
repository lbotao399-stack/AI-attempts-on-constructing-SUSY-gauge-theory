#!/usr/bin/env python3
"""Exact mixed occupied/gauge cumulant sign and mean-shift diagnostic."""
import sympy as s
from random import Random
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
rng=Random(20270102)
n=9
av=s.symbols("a:9"); z=s.symbols("z:9")
a=s.Matrix(av);Z=s.Matrix(z)
for _ in range(12):
    # Actual color structure: invariant spatial covariance tensored with adjoint I.
    U=s.Matrix(3,3,lambda i,j:s.Rational(rng.randrange(-2,3),5))
    C=s.kronecker_product(U.T*U+s.eye(3),s.eye(3));A=C.inv()
    @lru_cache(None)
    def wick(indices):
        if not indices:return s.S.One
        if len(indices)%2:return s.S.Zero
        return sum(C[indices[0],indices[k]]*wick(indices[1:k]+indices[k+1:]) for k in range(1,len(indices)))
    def expect(poly):
        p=s.Poly(s.expand(poly),*z)
        return sum(c*wick(tuple(i for i,k in enumerate(mon) for j in range(k))) for mon,c in p.terms())
    b=s.Matrix([s.Rational(rng.randrange(-3,4),5) for i in range(n)])
    nu=s.Matrix([s.Rational(rng.randrange(-3,4),5) for i in range(n)])
    L=s.Matrix([[s.Rational(rng.randrange(-3,4),7) for i in range(n)]])
    # SU2 invariant cubic: epsilon of three independent adjoint spatial slots.
    S3=s.det(s.Matrix([list(av[:3]),list(av[3:6]),list(av[6:9])]))
    Eaff3=-(a.T*A*nu)[0]
    R3=S3-Eaff3
    gradS=s.Matrix([s.diff(S3,x) for x in av]);gradR=s.Matrix([s.diff(R3,x) for x in av])
    atb=dict(zip(av,b));c=b+Z;atc=dict(zip(av,c))
    a2=-C*gradS.subs(atb, simultaneous=True)
    assert nu-C*gradR.subs(atb,simultaneous=True)==a2
    assert s.Matrix([expect(g.subs(atc,simultaneous=True)) for g in gradR])==gradR.subs(atb,simultaneous=True)
    M=s.eye(n)*s.Rational(1,9)
    W1=(L*(a-b))[0]
    W2=(-(L*a2)[0]+((a-b).T*M*(a-b))[0])
    W1c=W1.subs(atc,simultaneous=True);W2c=W2.subs(atc,simultaneous=True);R3c=R3.subs(atc,simultaneous=True)
    cov=lambda x,y:expect(x*y)-expect(x)*expect(y)
    assert cov(W1c,R3c)==(L*C*gradR.subs(atb,simultaneous=True))[0]
    d=expect(W2c)+(L*nu)[0]-cov(W1c,R3c)+cov(W1c,W1c)/2
    const=s.trace(M*C)+(L*C*L.T)[0]/2
    assert s.simplify(d-const)==0

# Exact local tag covariance: disjoint tag windows have zero covariance even if
# all are part of one extensive sum. A fixed-root covariance sums only overlaps.
nt=0
for _ in range(24):
    windows=[{i,(i+1)%6} for i in range(6)]
    vals=[[F(rng.randrange(-3,4),7) for _ in range(4)] for i in range(6)]
    xs=list(product([0,1],repeat=6))
    def val(i,t):
        u,v=sorted(windows[i]);return vals[i][2*t[u]+t[v]]
    def ex(fun):return sum(fun(t) for t in xs)/len(xs)
    root=rng.randrange(6)
    C=lambda j:ex(lambda t:val(root,t)*val(j,t))-ex(lambda t:val(root,t))*ex(lambda t:val(j,t))
    assert all(C(j)==0 for j in range(6) if not windows[root]&windows[j])
    assert sum(C(j) for j in range(6))==sum(C(j) for j in range(6) if windows[root]&windows[j])
    nt+=1
print(f"PASS: 12 exact color-Wick/mean-shift/positive-log cumulant identities, {nt} exact rooted shared-tag covariance checks")
