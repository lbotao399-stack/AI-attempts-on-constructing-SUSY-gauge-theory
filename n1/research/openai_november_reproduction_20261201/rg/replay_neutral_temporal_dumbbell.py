"""Exact Wilson spin word and neutral carrier checks."""
import sympy as s
from fractions import Fraction as F
from itertools import product
i=s.I
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-i],[i,0]]),s.diag(1,-1)]
g=[s.kronecker_product(p[0],t) for t in p]+[s.kronecker_product(p[1],s.eye(2))]
P=lambda k,e:(s.eye(4)-e*g[k])/2
A=P(2,1)*P(3,1)*P(2,-1)*P(3,-1)
B=P(3,1)*P(2,1)*P(3,-1)*P(2,-1)
r0=0
for a,b,r,eps in product((0,1),(0,1),(1,2,3,6,18),(-1,1)):
    assert s.simplify(s.trace([A,B][a]*P(0,eps)**r*[A,B][b]*P(0,-eps)**r))==s.Rational((-1)**(a+b),16)
    r0+=1
# Orthogonal projection to End(V1)'s identity intertwines all
# exact rational adjoint rotations (checked on all nine basis matrices).
u=[s.Matrix([[s.Rational(3,5),s.Rational(4,5),0],
            [-s.Rational(4,5),s.Rational(3,5),0],[0,0,1]]),
   s.Matrix([[1,0,0],[0,s.Rational(5,13),s.Rational(12,13)],
            [0,-s.Rational(12,13),s.Rational(5,13)]])]
assert all(v.T*v==s.eye(3) and v.det()==1 for v in u)
proj=lambda x:s.trace(x)*s.eye(3)/3
r1=0
for v,a,b in product(u,range(3),range(3)):
    e=s.zeros(3);e[a,b]=1
    assert proj(v*e*v.T)==v*proj(e)*v.T==proj(e)
    assert proj(proj(e))==proj(e)
    r1+=1
assert (F(1,9)**2/3)/F(1,3)==F(1,81)
print(r0,'exact spin path tests;',r1,'singlet projection tests; 1 contact normalization')
