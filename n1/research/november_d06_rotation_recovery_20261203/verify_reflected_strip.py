#!/usr/bin/env python3
"""Exact finite checks of R94 algebra; not an analytic transfer proof."""
from fractions import Fraction as Q
from itertools import product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def mazur(a):
    r2=dot(a,a)
    return tuple(r2*x for x in a)

# p=6, radial transform M(x)=||x||^2 x, rational coordinates.
pts=list(product(range(-2,3),repeat=3))
m=0
for x in pts:
    for y in pts:
        d=sub(x,y); z=sub(mazur(x),mazur(y))
        assert dot(d,d)**3<=16*dot(z,z)
        m+=1
print("Mazur p=6 exact vector pairs:",m)

# Finite real transfer with common central endpoint, colored coefficient,
# and projection only at remote seam. T>=0 and P commuting with T.
# Here T has simple rank-one perturbation of the identity. P projects
# onto constant vector. This tests ordering and the parity sewing.
nstate=3
P=[[Q(1,3) for j in range(nstate)] for i in range(nstate)]
T=[[Q(i==j)+Q(1) for j in range(nstate)] for i in range(nstate)]
def mm(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(nstate)) for j in range(nstate)] for i in range(nstate)]
def tr(A):
    return sum(A[i][i] for i in range(nstate))
def transpose(A):
    return list(map(list,zip(*A)))
def power(A,n):
    R=[[Q(i==j) for j in range(nstate)] for i in range(nstate)]
    for _ in range(n): R=mm(R,A)
    return R
assert mm(P,P)==P
assert mm(P,T)==mm(T,P)
# exact sqrt: T=I+3P, T^(1/2)=I+P
S=[[Q(i==j)+P[i][j] for j in range(nstate)] for i in range(nstate)]
assert mm(S,S)==T
points=((Q(1),Q(2),Q(-1)),(Q(2),Q(-1),Q(1)),(Q(-1),Q(0),Q(2)))
checks=0
for depth in (2,3):
    for j in range(1,depth):
        for odd in (0,1):
            bridge=mm(P,power(T,odd))
            Z=tr(mm(P,power(T,2*depth+odd)))
            assert Z>0
            for a in range(3):
                def f(v0,vj):
                    return mazur(sub(points[vj],points[v0]))[a]
                # A[remote,center], central coefficient is not factorizable
                A=[[sum(power(T,depth-j)[remote][u]*f(center,u)*power(T,j)[u][center]
                         for u in range(nstate))
                    for center in range(nstate)] for remote in range(nstate)]
                raw=Q(0)
                for center,pos,neg in product(range(nstate),repeat=3):
                    raw+=bridge[neg][pos]*A[pos][center]*A[neg][center]
                square=mm(A,transpose(A))
                if odd: square=mm(mm(S,square),S)
                assert raw==tr(mm(P,square))
                assert raw/Z>=0
                checks+=1
print("Central endpoint/remote projected transfer checks:",checks)

# Scalar threshold exponents: use exact rational arithmetic.
Qp=Q
checks=0
for x,y,k,want in ((Q(4,15),Q(7,15),3,Q(8,15)),(Q(9,34),Q(8,17),2,Q(9,17))):
    az=1-Q(11,3)*x
    assert 2*x==k*az+y==1-y==want
    assert x<y<2*x and az>0
    checks+=4
assert Q(9,17)+Q(1,2)==Q(35,34)
assert Q(35,34)-Q(7,15)==Q(287,510)
assert 4*Q(7,60)==Q(7,15)
checks+=3
print("Optimized exponent checks:",checks)
