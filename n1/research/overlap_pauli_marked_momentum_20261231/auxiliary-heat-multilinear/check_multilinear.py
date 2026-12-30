#!/usr/bin/env python3
"""Exact algebraic diagnostics, not a substitute for Lean source proofs.
Uses original Pauli, gamma, AP and complete hard-two read conventions.
All polynomial coefficients and matrix checks are symbolic/rational.
No approximate sampling of the smooth radial derivative."""
import sympy as s
from itertools import product
from random import Random
I=s.I
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
Gamma=s.kronecker_product(s.diag(1,1,-1,-1),s.eye(3))
def color(a,b):
    return s.Matrix(3,3,lambda j,k:s.expand(s.trace(P[j]*a*P[k]*b.H)/2))
def normmat(A):return A.applyfunc(s.expand)
def wilson(C):
    # N=1, all four AP seam signs negative and all endpoints coincide.
    H=-s.eye(12)
    for i in range(4):
        hop=-s.kronecker_product(s.eye(4),C[i])
        H+=s.eye(12)-(hop+hop.H)/2+s.kronecker_product(G[i],s.eye(3))*(hop-hop.H)/2
    return normmat(Gamma*H)
def pol(U,V,W,Z):
    return [color(U[j]*V[j],W[j]*Z[j]) for j in range(4)]
rng=Random(2132)
counts={'actual quartic mixed':0,'degree/derivatives':0,'read support':0}
killed={}
t=s.symbols('t',real=True)
for _ in range(5):
    U,V=([s.Matrix(2,2,lambda i,j:rng.randrange(-1,2)+I*rng.randrange(-1,2)) for _ in range(4)] for _ in range(2))
    W=[u+t*v for u,v in zip(U,V)]
    act=wilson(pol(W,W,W,W))
    for m in range(1,7):
        # Actual diagonal quartic coefficient: sum over all ways to place
        # m derivative slots among the four ordered arguments, then m!.
        got=act.diff(t,m).subs(t,0).applyfunc(s.expand)
        expected=s.zeros(12)
        for bits in product((0,1),repeat=4):
            if sum(bits)==m:
                expected+=wilson(pol(*(V if b else U for b in bits)))-3*Gamma
        expected*=s.factorial(m)
        assert got==expected,(m,got,expected)
        counts['actual quartic mixed']+=1
    if any(color(U[j]*V[j],U[j]*V[j])!=color(V[j]*U[j],V[j]*U[j]) for j in range(4)):
        killed['commute hard-two fine factors']=True
    assert act.diff(t,5)==s.zeros(12)
    killed['differentiate H as quadratic in fine links']=act.diff(t,4)!=s.zeros(12)
# Exact N=1 all-fine raw g=tI witness. On group arrays t only ±1 here;
# arbitrary real raw matrices do not enjoy uniform H≤13 or remainder≤2.
H=wilson(pol(*([[t*s.eye(2)]*4]*4)))
assert H==(3+4*t**4)*Gamma
killed['erroneous global raw H bound']=(3+4*2**4)>13
T=s.expand(1-(3+4*t**4)**2/256)
for k in range(1,7):
    p=s.Poly(T**k,t)
    assert p.degree()==8*k
    assert p.LC()==(-s.Rational(1,16))**k
    assert s.diff(p.as_expr(),t,8*k+1)==0
    for m in range(1,7):
        assert s.diff(p.as_expr(),t,m).subs(t,1)==sum(c*s.factorial(j)/s.factorial(j-m) for (j,),c in p.terms() if j>=m)
        counts['degree/derivatives']+=1
killed['erroneous degree4k of raw slack powers']=s.Poly(T**3,t).degree()!=12
# Star is REAL-linear (nonholomorphic). The second color argument cannot
# be treated as complex-linear.
A=s.Matrix([[1,I],[1,0]]); B=s.Matrix([[I,1],[0,1]])
assert color(A,I*B)==-I*color(A,B) and color(A,B)!=s.zeros(3)
killed['treat polarized adjoint as complex bilinear']=True
# Nonlinear physical chart higher derivatives are not ambient quartic
# derivatives. Actual first link is exp(i t sigma_3), second is identity.
U=s.diag(s.exp(I*t),s.exp(-I*t))
R=color(U,U)
expr=s.trigsimp(s.expand_complex(R[0,0]))
assert expr==s.cos(2*t)
assert s.diff(expr,t,6).subs(t,0)==-64
killed['infer sixth angle derivative zero from quartic ambient']=True
# Complete read set on large-enough representative AP torus. Include
# both hard-two constituents; the original row-rooted radius suffices;
# endpoint union+halo is the retained source interface.
for N in (1,2,3,6,7):
    sites=list(product(range(N),repeat=4))
    x=(0,)*4;y=(1%N,0,0,0)
    def dist(a,b):return max(min((u-v)%N,(v-u)%N) for u,v in zip(a,b))
    for k in (0,1,2):
        core={z for z in sites if dist(x,z)<=2*k}
        read={z for z in sites if dist(x,z)<=2*k+2 or dist(y,z)<=2*k+2}
        def edges(region):
            return {(z,i) for z in region for i in range(4) if
                    tuple((v+(j==i))%N for j,v in enumerate(z)) in region}
        def fine(E):
            ans=set()
            for z,i in E:
                first=tuple((2*v+1)%(2*N) for v in z)
                second=tuple((v+(j==i))%(2*N) for j,v in enumerate(first))
                ans|={(first,i),(second,i)}
            return ans
        assert fine(edges(core))<=fine(edges(read))
        # exact parity root distinguishes the two constituents even on N=1.
        exact=fine(edges(read))
        first_only={(tuple((2*v+1)%(2*N) for v in z),i) for z,i in edges(read)}
        assert len(exact)==2*len(edges(read))
        assert first_only < exact
        killed['drop second fine read in hard-two map']=bool(exact-first_only)
        counts['read support']+=1
assert len(killed)==7 and all(killed.values()),killed
print('exact cases',counts)
for name in sorted(killed):print('KILLED',name)
print('PASS')
