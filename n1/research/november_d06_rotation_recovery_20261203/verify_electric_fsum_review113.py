#!/usr/bin/env python3
"""Independent exact finite Fock tensor audit of relative Cholesky derivatives.
No lattice asymptotic, Gauss measure or analytic locality is asserted by this fixture.
"""
import itertools
from random import Random
import sympy as s

rng = Random(1132026)
m = 4
D = 2 ** m
I = s.eye(D)
states = [[i for i in range(m) if (x >> i) & 1] for x in range(D)]
cs = []
for i in range(m):
    a = s.zeros(D)
    for x in range(D):
        if (x >> i) & 1:
            a[x ^ (1 << i), x] = (-1) ** sum(1 for j in states[x] if j < i)
    cs.append(a)

def z():
    return s.zeros(D)

def gamma(M):
    out = z()
    out[0,0] = 1
    for x in range(1,D):
        for y in range(1,D):
            L, R = states[x], states[y]
            if len(L) == len(R):
                out[x,y] = M.extract(L,R).det()
    return out

def gamma_derivative(M,H):
    out = z()
    for x in range(1,D):
        for y in range(1,D):
            L,R=states[x], states[y]
            if len(L)!=len(R):
                continue
            for k in range(len(R)):
                mat=M.extract(L,R)
                mat[:,k]=H.extract(L,[R[k]])
                out[x,y]+=mat.det()
    return out

def dg(M):
    out=z()
    for i,j in itertools.product(range(m),repeat=2):
        out+=M[i,j]*cs[i].T*cs[j]
    return out

def annih_pair(M):
    out=z()
    for i,j in itertools.product(range(m),repeat=2):
        out+=M[i,j]*cs[i]*cs[j]
    return out

def mat_asym():
    out=s.zeros(m)
    for i in range(m):
        for j in range(i+1,m):
            out[i,j]=s.Rational(rng.randint(-4,4),5)
            out[j,i]=-out[i,j]
    return out

cases=0
for _ in range(12):
    T=s.Matrix(m,m,lambda i,j: s.Rational(rng.randint(-3,3),4))
    Q=s.eye(m)+T.T*T
    R=s.Matrix(m,m,lambda i,j: s.Rational(rng.randint(-3,3),3))
    dQ=R+R.T
    A=mat_asym()
    dA=mat_asym()
    X=annih_pair(A); dX=annih_pair(dA)
    assert X*dX==dX*X
    L=I+X+X**2/2
    assert X**3==z()
    dL=dX+X*dX
    G=gamma(Q)
    dG=gamma_derivative(Q,dQ)
    J=L*G
    rel=J.inv()*(dL*G+L*dG)
    assert rel == annih_pair(Q.T*dA*Q)+dg(Q.inv()*dQ)
    assert G*G==gamma(Q*Q)
    assert all(G.inv()*cs[i]*G==sum((Q[i,j]*cs[j] for j in range(m)),z()) for i in range(m))
    cases+=1
print(f"PASS: {cases} exact noncommuting four-mode exterior/annihilator Cholesky derivative fixtures")
