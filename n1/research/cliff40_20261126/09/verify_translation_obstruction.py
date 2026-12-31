"""Exact arithmetic controls for the fixed centered pin translation obstruction.

This verifies the raw centered-cell path counts and Gram trace deficits at
several ratios. The general determinant obstruction follows analytically
from its trace coefficient, not an approximate determinant calculation.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as sp

def trsq(A):
    return sum(v*v for v in A)

def adjoint_z(n):
    a=F(n*n-1,n*n+1); b=F(2*n,n*n+1)
    assert a*a+b*b==1
    R=(a*a-b*b,-2*a*b,F(0),2*a*b,a*a-b*b,F(0),F(0),F(0),F(1))
    return a,b,R

I=(F(1),F(0),F(0),F(0),F(1),F(0),F(0),F(0),F(1))
for L in (3,5,7):
    h=(L-1)//2
    for n in (2,7,100):
        a,b,R=adjoint_z(n)
        Qd=L**2*factorial(2*L-2)*(n*n+1)**2
        D=2*Qd**2
        diff=F(0)
        for x in product(range(-h,h+1),repeat=4):
            ell=sum(map(abs,x))
            N=factorial(ell)
            for c in x:
                N//=factorial(abs(c)) # multinomial count
            assert factorial(2*L-2)%N==0
            p=F(x[0],ell) if x[0]>0 else F(0)
            # Fraction with first axis step, all other paths identity.
            P=tuple((1-p)*i+p*r for i,r in zip(I,R))
            assert trsq(P)==3-p*(1-p)*trsq(tuple(i-r for i,r in zip(I,R)))
            assert all((v*Qd/L**2).denominator==1 for v in P)
            diff+=F(4,L**4)*(3-trsq(P))
        assert F(0)<F(8,L**4)*b*b<=diff<=12
        k=-D*diff
        assert k.denominator==1 and k!=0
        q0=12*D+L**3*(L*L-1)+1
        m=F(1,D*q0)
        assert abs(k)<q0 and k%q0!=0
        assert 0<m<F(2,L**3*(L*L-1))
        print("L",L,"n",n,"trace deficit",diff,"leading integer k",k,"q0 nondivisor",q0)
# Standard complex Euclidean Clifford representation with Gaussian integer entries.
i=sp.I
pauli=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-i],[i,0]]),sp.diag(1,-1)]
Z=sp.zeros(2); Id=sp.eye(2)
gamma=[Z.row_join(-i*s).col_join((i*s).row_join(Z)) for s in pauli]
gamma += [Z.row_join(Id).col_join(Id.row_join(Z))]
for mu,nu in product(range(4),repeat=2):
    assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]==(2*sp.eye(4) if mu==nu else sp.zeros(4))
    assert gamma[mu].H==gamma[mu]
    assert all(sp.re(x).is_Integer and sp.im(x).is_Integer for x in gamma[mu])
print("canonical Euclidean gamma matrices: exact Clifford and Gaussian integrality PASS")
