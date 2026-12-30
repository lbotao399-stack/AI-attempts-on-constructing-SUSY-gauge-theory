"""Exact canonical free curvature convolution with first position-moment.
A potential conformal-trace Ward ingredient, not the one-loop amplitude.
"""
import sympy as s
from itertools import combinations,product
p=s.symbols('p0:4',real=True);q=sum(t*t for t in p)
planes=list(combinations(range(4),2))
Q=s.Matrix(6,4,lambda a,k: p[planes[a][0]]*int(k==planes[a][1])-p[planes[a][1]]*int(k==planes[a][0]))
C=Q*Q.T/q
# orthonormal Hodge basis (sqrt2 factors replaced by division by2 in compressions)
B=s.Matrix([[1,0,0],[0,1,0],[0,0,1],[0,0,1],[0,-1,0],[1,0,0]])
assert s.simplify(Q.T*Q-q*s.eye(4)+s.Matrix(p)*s.Matrix(p).T)==s.zeros(4)
assert (B.T*C*B/2-s.eye(3)/2).applyfunc(s.factor)==s.zeros(3)
A=[]
for mu in range(4):
    a=(q*B.T*C*s.diff(C,p[mu])*B/2).applyfunc(s.factor)
    assert (a+a.T).applyfunc(s.factor)==s.zeros(3)
    assert all(s.Poly(z,*p).total_degree()<=1 for z in a)
    A.append(a)
    print('p² plus-block C dC mu=',mu);print(a)
# Integrated unweighted scalar quadratic insertion gives C²=C; plus-plus compression constant, contact only.
assert (C*C-C).applyfunc(s.factor)==s.zeros(6)
print("PASS exact nonlocal first-moment connection; no interacting Ward or contact computation")
