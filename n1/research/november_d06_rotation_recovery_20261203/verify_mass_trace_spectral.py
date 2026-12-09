#!/usr/bin/env python3
"""Exact finite / one-variable diagnostics only; no cutoff-convergence claim."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, comb
from collections import Counter
from dataclasses import dataclass

counts = Counter()
def ck(key, cond):
    if not cond:
        raise AssertionError(key)
    counts[key] += 1

def qm(q,r):
    w,x,y,z=q; a,b,c,d=r
    return (w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,
            w*c-x*d+y*a+z*b,w*d+x*c-y*b+z*a)
def qc(q):
    return (q[0], *(-x for x in q[1:]))
def tr_ad(q):
    return sum(qm(qm(q,v),qc(q))[i] for i,v in
               enumerate([(0,1,0,0),(0,0,1,0),(0,0,0,1)],1))
unit=(1,0,0,0)
A=(F(3,5),F(4,5),0,0)
B=(F(5,13),0,F(12,13),0)
for n in range(5):
    for word in product([A,B,qc(A),qc(B)],repeat=n):
        u=unit
        for v in word:
            u=qm(u,v)
        ck('SU2 actual conjugation vs deficit',3-tr_ad(u)==4*sum(x*x for x in u[1:]))

@dataclass(frozen=True)
class Z:
    a:int=0
    b:int=0
    def __add__(self,o):
        if type(o) is int: o=Z(o)
        return Z(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __mul__(self,o):
        if type(o) is int: o=Z(o)
        return Z(self.a*o.a-self.b*o.b,self.a*o.b+self.b*o.a)
    def bar(self): return Z(self.a,-self.b)
def inn(u,v): return sum(a.bar()*b for a,b in zip(u,v))
def cols(A): return list(zip(*A))
for n in range(1,6):
    for k in range(4):
        A=[[Z(i+j+1,2*i-j+k) for j in range(n)] for i in range(2)]
        Bm=[[Z(2*i-j+2,k*i+j+1) for j in range(n)] for i in range(3)]
        C,D=cols(A),cols(Bm)
        tr=sum(inn(C[i],C[j])*inn(D[j],D[i]) for i,j in product(range(n),repeat=2))
        rhs=sum(absz.a**2+absz.b**2 for row,col in product(A,Bm) for absz in [inn(row,col)])
        ck('complex Gram trace and HS norm',tr==Z(rhs) and rhs>=0)

# Positive, integer-weighted single-variable cubature matches first 4 moments of N(0,1).
atoms=[(-3,1),(-1,27),(0,16),(1,27),(3,1)]
for j,target in enumerate([1,0,1,0,3]):
    ck('Gaussian integer cubature moments',sum(w*n**j for n,w in atoms)==72*target)
# 3 colour pairs X=2*(a*U+b*V), Y=2*(c*U+d*V). Evaluate all Cartesian atoms,
# not Wick's formula or a library moment routine.
for a,b,c,d in [(1,2,2,-3),(2,1,1,-2),(1,0,1,0)]:
    states=[(4*(a*u+b*v)**2,4*(c*u+d*v)**2,m*n) for (u,m),(v,n) in product(atoms,repeat=2)]
    sx=sy=sxy=0
    for triple in product(states,repeat=3):
        x=sum(x for x,y,w in triple); y=sum(y for x,y,w in triple)
        w=triple[0][2]*triple[1][2]*triple[2][2]
        sx+=w*x; sy+=w*y; sxy+=w*x*y
    Z0=72**6
    ck('3-colour squared-norm covariance',sxy*Z0-sx*sy==Z0**2*96*(a*c+b*d)**2)

# Laurent recurrence at ALL sites including origin; exact periodic Green of
# (r+1/r)-T-T^-1 with 0<r<1. Both forward and backward clocks are included.
for r in (F(1,5),F(3,5),F(9,10)):
    for N in range(3,14):
        G=[r*(r**t+r**(N-t))/((1-r*r)*(1-r**N)) for t in range(N)]
        for t in range(N):
            ck('periodic Poisson origin/interior',(r+1/r)*G[t]-G[(t-1)%N]-G[(t+1)%N]==(t==0))
            if t<=N//2:
                ck('backward to midpoint',r**(N-t)<=r**(N//2))

for v in product(range(-2,3),repeat=3):
    for w in [(2,-1,3),(-1,-1,0),(0,0,0)]:
        dot=lambda a,b: sum(x*y for x,y in zip(a,b))
        minors=[v[i]*w[j]-v[j]*w[i] for i,j in combinations(range(3),2)]
        ck('spatial wedge identity',dot(v,v)*dot(w,w)-dot(v,w)**2==dot(minors,minors))

def triangle(a,b):
    return sum(F((-1)**j*comb(b+1,j),(b+1)*(a+j+1)) for j in range(b+2))
for a,b in product(range(8),repeat=2):
    ck('radial simplex exact',triangle(a,b)==F(factorial(a)*factorial(b),factorial(a+b+2)))
ck('threshold',96*triangle(3,3)/36==F(1,420))
ck('threshold-to-Laplace',F(factorial(8),420)==96)
for k in range(15):
    ws=[F(1,7),F(2,7),F(3,7),F(4,7)]
    rs=[F(0),F(1,7),F(1,2),F(1)]
    ck('one-power tilt',sum(w*r*r**k for w,r in zip(ws,rs))==sum(w*r**(k+1) for w,r in zip(ws,rs)))
for label,n in counts.items(): print(f'{n:4} {label}')
print(f'PASS: {sum(counts.values())} exact checks (not physical limit/H3)')
