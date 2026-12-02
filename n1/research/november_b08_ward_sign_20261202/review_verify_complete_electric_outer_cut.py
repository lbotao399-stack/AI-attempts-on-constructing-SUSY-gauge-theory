#!/usr/bin/env python3
"""Independent original-gamma review of the full electric primitive.

Uses the native transfer frame, all 64 states, and a metric different
from the author's finite fixture. No gauge sampling or Ward sign test.
"""
import sympy as s
import json
from pathlib import Path
from fractions import Fraction as F

I=s.I
eye2=s.eye(2)
z=s.zeros(2)
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
eps=I*p[1]
def block(a,b,c,d):
    return a.row_join(b).col_join(c.row_join(d))
g=[block(eye2,z,z,-eye2)]+[block(z,I*q,-I*q,z) for q in p]
reader=[block(z,eye2,eye2,z)]+[block(z,I*q,-I*q,z) for q in p]
u=block(eye2,-eye2,eye2,eye2)/s.sqrt(2)
ct=block(z,eps,eps,z)
cr=block(-eps,z,z,eps)
assert u.H*u==s.eye(4) and u.det()==1
assert all(s.simplify(u*g[k]*u.H-reader[k])==s.zeros(4) for k in range(4))
assert s.simplify(u.conjugate()*ct*u.H-cr)==s.zeros(4)
ann=s.SparseMatrix([[0,1],[0,0]])
parity=s.diag(1,-1)
c=[s.SparseMatrix(s.kronecker_product(*([parity]*k+[ann]+[eye2]*(5-k)))) for k in range(6)]
root=s.Matrix([[1,s.Rational(1,5),s.Rational(1,7)],
               [s.Rational(1,5),1,0],
               [s.Rational(1,7),0,1]])
zero=s.SparseMatrix.zeros(64)
d=[[sum((root[a,b]*c[2*b+r] for b in range(3)),zero.copy()) for r in range(2)] for a in range(3)]
nambu={a:[sum((eps[r,q]*d[a][q].H for q in range(2)),zero.copy()) for r in range(2)]+d[a] for a in range(3)}
rows={}
for i in range(3):
    for a in range(3):
        rows[i,a]=[sum(((g[0]*g[i+1])[r,q]*nambu[a][q] for q in range(4)),zero.copy()) for r in range(4)]
checks=7
for i in range(3):
    for a in range(3):
        for j in range(3):
            for b in range(3):
                lhs=sum((rows[i,a][r].H*rows[j,b][r] for r in range(4)),zero.copy())
                pa=sum((sum((p[i][r,q]*d[a][q] for q in range(2)),zero.copy()).H*sum((p[j][r,q]*d[b][q] for q in range(2)),zero.copy()) for r in range(2)),zero.copy())
                pc=sum((sum((d[a][q].H*p[i][q,r] for q in range(2)),zero.copy()).H*sum((d[b][q].H*p[j][q,r] for q in range(2)),zero.copy()) for r in range(2)),zero.copy())
                assert lhs==pa+pc,(i,a,j,b)
                checks+=1
q=F(12,13)
assert 2*4096*(512+4608)/q < 2**27
assert F(4,39)>F(1,13)
assert F(2,3)*(13*2**85+2**49+48)<2**90
checks+=3
result={'status':'PASS','independent_checks':checks,'full_fock_states':64,
        'native_original_gamma_coefficients':81,
        'native_to_current_reader_basis_verified':True,
        'extensive_constant_checks':3,
        'basis_conversion':'(1/sqrt(2))*[[I,-I],[I,I]], determinant one',
        'scope':'Independent direct original-gamma coefficient and localization-constant review; no Ward sign claim'}
print(json.dumps(result,indent=2))
