#!/usr/bin/env python3
"""Independent exact checks of local heat supplier arithmetic.
Weights use powers of 2 and rational integers; no floating-point
matrix test is a proof of the owner's regularity/functional calculus."""
from itertools import product
from fractions import Fraction as F
import sympy as S
from random import Random
counts={}; kills={}

def dist(x,y,n):
    return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
vol=0
for n in (1,2,3,4,5):
    p=(0,)*4
    sites=list(product(range(n),repeat=4))
    for r in range(n+1):
        k=sum(dist(p,q,n)<=r for q in sites)*12
        assert k<=12*(2*r+1)**4
        if r==0:
            assert k==12
            kills.setdefault('forget spin/color multiplicity',(n,r,k))
        vol+=1
    if n>=3:
        q=(n-1,0,0,0)
        assert dist(p,q,n)==1
        kills.setdefault('forget periodic shortest distance',(n,p,q))
counts['ball shell tests']=vol

# Exact absolute row multiplication on periodic finite index sets, weight 2^d.
def d1(i,j,n): return min((i-j)%n,(j-i)%n)
def w(i,j,n): return F(2)**d1(i,j,n)
def row(A,n,i): return sum(w(i,j,n)*abs(A[i][j]) for j in range(n))
def mm(A,B,n):
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
rng=Random(178219)
nr=0
for n in (2,3,4,7):
    for _ in range(20):
        A=[[F(rng.randrange(-3,4),5) for j in range(n)] for i in range(n)]
        B=[[F(rng.randrange(-3,4),5) for j in range(n)] for i in range(n)]
        C=mm(A,B,n)
        ba=max(row(A,n,i) for i in range(n)); bb=max(row(B,n,i) for i in range(n))
        for i in range(n):
            assert row(C,n,i)<=ba*bb
            nr+=1
counts['weighted row products']=nr
A=[[F(int(i==0 and j==1)) for j in range(5)] for i in range(5)]
B=[[F(int(i==1 and j==2)) for j in range(5)] for i in range(5)]
assert row(mm(A,B,5),5,0)==4
kills['forget intermediate spatial weight']='two nearest-hop matrix entries'

# Scalar interpolation exact: let log2 time unit, sigma=log2, u=2t log2,
# and r multiple of denominator 4M+2. All exponents integers.
nc=0
for M,C,t in product((0,1,2,5,8),(1,2,4,16),range(0,9)):
    den=4*M+2
    for k in range(0,30):
        r=k*den
        spec=F(2)**(-2*t)
        loc=C*(F(2)**(4*t*M-r))
        target=C*(F(2)**(-t-k))
        z=min(spec,loc)
        assert z<=target
        nc+=1
        if z>F(2)**(-t-k):
            kills.setdefault('omit common localization prefactor',(M,C,t,r))
        if z>C*F(2)**(-t-r):
            kills.setdefault('keep old spatial rate without balancing',(M,C,t,r))
counts['interpolation checks']=nc

# Physical same quaternionic J and nonreal orthonormal pair.
J=S.diag(S.Matrix([[0,1],[-1,0]]),S.Matrix([[0,1],[-1,0]]))
u=S.Matrix([S.Rational(3,5),0,S.I*S.Rational(4,5),0])
v=-J*u.conjugate()
W=S.Matrix.hstack(u,v)
P=W*W.H
Q=S.eye(4)-P
assert P*P==P and P.H==P
assert P*J==J*P.conjugate()
assert Q*J==J*Q.conjugate()
# Distinct scalar heat factors times spectral projections.
T=S.Rational(1,32)*P+S.Rational(1,8)*Q
PT=P*T; QT=Q*T
cre=QT*J; rem=(PT*J).H
assert cre*Q.conjugate()==cre
assert P.conjugate().H*rem==rem
assert rem==J.H*PT.H
assert rem!=PT.H*J.H
kills['wrong removal adjoint order']='exact nonreal quaternionic projector'
assert cre*Q!=cre
kills['omit conjugation on projected leg']='exact nonreal quaternionic projector'
assert cre*P.conjugate()==S.zeros(4)
kills['wrong occupied band in creation']='exact nonreal quaternionic projector'

print('exact checks',counts)
for k,v in kills.items(): print('KILLED',k,v)
assert len(kills)==8,kills
print('PASS finite exact local arithmetic diagnostics.')
