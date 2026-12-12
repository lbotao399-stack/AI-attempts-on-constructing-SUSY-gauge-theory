#!/usr/bin/env python3
"""Finite exact rank, orbit Laurent, and AP/P emitted spin-colour checks."""
from fractions import Fraction as Q
from itertools import product
import sympy as s
I=s.I
z=s.symbols('z',nonzero=True)
t,x=s.symbols('t x')
c0=(z+1/z)/2
ss=(z-1/z)/(2*I)
eye3=s.eye(3)
L=[s.Matrix(p) for p in ([[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]])]

def rot(t,L):
    return eye3+2*t/(1+t*t)*L+2*t*t/(1+t*t)*L**2

P=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1))
zero=s.zeros(2); eye2=s.eye(2); eye4=s.eye(4)
g=[zero.row_join(-I*p).col_join((I*p).row_join(zero)) for p in P]
g.append(zero.row_join(eye2).col_join(eye2.row_join(zero)))
g5=g[0]*g[1]*g[2]*g[3]
kr=s.kronecker_product

ranks=0
for mu,axis,a,sgn in product(range(4),range(3),(s.Rational(1,4),s.Rational(2,5)),(-1,1)):
    S=eye3+ss*L[axis]+(1-c0)*L[axis]**2
    base=rot(a,L[(axis+1)%3])
    d=(S-eye3)*base
    pm=(eye4-g[mu])/2
    pp=(eye4+g[mu])/2
    M=s.zeros(24)
    M[:12,12:]=-sgn*kr(g5*pm,d)
    M[12:,:12]=-sgn*kr(g5*pp,d.T)
    W=M.applyfunc(s.expand)
    C=[W.applyfunc(lambda g:g.coeff(z,j)) for j in (-1,0,1)]
    V=s.Matrix.hstack(*C)
    assert C[0].rank()==4 and C[2].rank()==4 and V.rank()==8
    assert C[0].H==C[2] and C[1].H==C[1]
    ranks+=1

degs=0
for d,b in product(range(1,6),(-2,0,3)):
    A=s.diag(*range(1,6))+b*s.ones(5)
    J=s.diag(*[bool(j<d)*(-1)**j for j in range(5)])
    f=(A+t*J-x*s.eye(5)).det(method="domain-ge")
    assert s.Poly(f,t).degree()==d
    degs+=1

spin=0
for side,i,j,a,b in product((-1,1),range(3),range(3),range(2),range(2)):
    e=s.zeros(3)
    e[i,j]=1
    p=s.Matrix([1,side*I,0])/s.sqrt(2)
    other=p.conjugate()
    ix=(0,2) if side==1 else (1,3)
    iy=(1,3) if side==1 else (0,2)
    u=kr(eye4[:,ix[a]],p)
    v=kr(eye4[:,iy[b]],other)
    for gm,co in ((eye4,e),(g[2],e),(g[3],e),(g[0],e-e.T),(g[1],e-e.T)):
        assert (v.H*kr(g5*gm,co)*u)[0]==0
        spin+=1

tax=0
for k in range(250):
    assert (2*k+1)**2*Q(1,2)**k<=8
    tax+=1
for m,e in product((Q(-1,5),Q(-1,80),Q(-1,129)),(Q(1,1000),0,Q(-1,1000))):
    c=1+m-e
    assert m+1-c==e and (1-c)/2==(-m+e)/2
print(f"{ranks} exact Wilson two-site Laurent column/rank profiles; {degs} affine characteristic degrees")
print(f"{spin} resonant spin/color zeros; {tax} exact adaptive paired-rank budgets")
