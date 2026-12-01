"""Exact Wilson carrier contraction and charged-tube arithmetic."""
from itertools import product
from fractions import Fraction as F
import sympy as s
I=s.I
Q=[s.eye(2),s.Matrix([[0,I],[I,0]]),s.Matrix([[0,1],[-1,0]]),s.diag(I,-I)]
def su(v):
    norm=sum(x*x for x in v)
    assert norm==1
    return sum((x*M for x,M in zip(v,Q)), s.zeros(2))
U=[su((s.Rational(3,5),s.Rational(4,5),0,0)),
   su((s.Rational(5,13),0,s.Rational(12,13),0)),
   su((s.Rational(8,17),0,0,s.Rational(15,17)))]
P=[-I*t for t in Q[1:]]
def adj(U):
    return s.Matrix(3,3,lambda a,b: s.expand(s.trace(P[a]*U*P[b]*U.H)/2))
def ve(A): return s.Matrix(list(A))
checks=0
for rep in (lambda U:U,adj):
  for G1,G2,H1,H2 in product(U,repeat=4):
    A,B,X,Y=map(rep,(G1,G2,H1,H2))
    d=A.rows
    # The adjoint contraction of two transported open-line endpoints;
    # conjugated right site representation acts on row-vectorized right index.
    C=s.kronecker_product(X,Y.conjugate())
    assert s.expand((ve(B).H*C*ve(A))[0]/d-s.trace(B.H*X*A*Y.H)/d)==0
    assert s.expand((ve(A).H*ve(A))[0]/d-1)==0
    checks+=1
for N in (36,48,144):
    for a in (F(1,100),F(1,1000),F(1,20)):
        x=a/(24*N**3)
        # -log(1-x) <= x/(1-x)
        assert 6*N**3*x/(1-x)<a/2
print(checks,'exact normalized fundamental/adjoint carrier contractions; 9 signed-mass tube bounds')
