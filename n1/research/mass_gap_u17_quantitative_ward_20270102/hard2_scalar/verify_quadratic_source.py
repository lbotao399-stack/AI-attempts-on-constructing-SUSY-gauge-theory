#!/usr/bin/env python3
"""Exact selected-Gaussian quadratic tilt identities on ideal flat hard2 stencil (not the actual own-window selected covariance).
No test here establishes the interacting occupied source cap or mean row M.
"""
import sympy as sp
from random import Random
from fractions import Fraction as Q
from itertools import combinations
from verify_flat_stencil import direct, bits, axes, plaquette

rng=Random(20270102)
A=sp.Matrix(direct(1).toarray().tolist());C=A.inv();d=A.rows
rows=[]
for b in bits:
    for mu,nu in combinations(axes,2):
        r=[0]*d
        for (cell,i),sign in plaquette(b,mu,nu):r[i]+=sign
        rows.append(r)
assert len(rows)==96
assert sp.Matrix(rows).T*sp.Matrix(rows)==A
for n in (2,8,16):
    ids=rng.sample(range(len(rows)),n);B=sp.Matrix([rows[i] for i in ids])
    w=[sp.Rational(rng.randrange(1,5),16) for _ in ids];W=sp.diag(*w)
    theta=sp.Rational(1,10);m=sp.Matrix([sp.Rational(rng.randrange(-5,6),7) for _ in ids])
    K=B.T*W*B;At=A-theta*K;Ct=At.inv();R=B*C*B.T
    det_active=sp.cancel(At.det()/A.det());det_rows=(sp.eye(n)-theta*R*W).det()
    assert det_active==det_rows and det_active>0
    mean_completed=(m.T*W*m+theta*m.T*W*B*Ct*B.T*W*m)[0]
    mean_rows=(m.T*W*(sp.eye(n)-theta*R*W).inv()*m)[0]
    assert mean_completed==mean_rows
    assert mean_rows>= (m.T*W*m)[0]
    print(f'PASS exact ideal flat stencil mask diagnostic n={n}: determinant and Woodbury mean')
# Exact weighted Cauchy push algebra on arbitrary rational rows (not a model of physical M).
for _ in range(100):
    M=[[Q(rng.randrange(-5,6),7) for _ in range(5)] for _ in range(8)]
    w=[Q(rng.randrange(1,6),9) for _ in M];k=[Q(rng.randrange(-5,6),11) for j in range(5)]
    rho=max(sum(map(abs,r)) for r in M)
    wp=[rho*sum(w[i]*abs(M[i][j]) for i in range(8)) for j in range(5)]
    lhs=sum(w[i]*(sum(M[i][j]*k[j] for j in range(5)))**2 for i in range(8))
    rhs=sum(wp[j]*k[j]**2 for j in range(5))
    assert lhs<=rhs and sum(wp)<=rho*rho*sum(w)
print('PASS 100 exact rational weighted mean-source push inequalities')
