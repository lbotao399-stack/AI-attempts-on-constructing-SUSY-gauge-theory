#!/usr/bin/env python3
"""Exact independent check for RadialWickSymbol jet definitions.
Ordinary polynomial source; X coefficients are linear in each exterior slot.
No Wick Gaussian or source registration assertion.
"""
import sympy as s
from functools import lru_cache
from random import Random
x=s.symbols('x0:4'); t=s.symbols('t'); rng=Random(271)
Z=(0,0,0)
def poly():
    v=s.Integer(rng.randint(-2,2))
    for i in range(4):
        v+=rng.randint(-2,2)*x[i]
    for i,j in [(0,1),(1,2),(2,3),(3,0),(2,2)]:
        v+=rng.randint(-2,2)*x[i]*x[j]
    v+=rng.randint(-2,2)*x[0]*x[1]*x[2]
    return s.expand(v)
A0=[[poly() for a in range(3)] for mu in range(4)]
X=[poly() for _ in range(3)]
def cross(A,B):
    return [s.expand(A[1]*B[2]-A[2]*B[1]),s.expand(A[2]*B[0]-A[0]*B[2]),s.expand(A[0]*B[1]-A[1]*B[0])]
def diff(V,mu):return [s.diff(v,x[mu]) for v in V]
B=[[[s.diff(A0[nu][a],x[mu])-s.diff(A0[mu][a],x[nu]) for a in range(3)] for nu in range(4)] for mu in range(4)]
A=[[s.expand(s.integrate(t*sum(x[r]*B[r][mu][a].subs(dict(zip(x,[t*u for u in x])),simultaneous=True) for r in range(4)),(t,0,1))) for a in range(3)] for mu in range(4)]
assert all(s.expand(sum(x[mu]*A[mu][a] for mu in range(4)))==0 for a in range(3))
assert all(s.expand(s.diff(A[nu][a],x[mu])-s.diff(A[mu][a],x[nu])-B[mu][nu][a])==0 for mu in range(4) for nu in range(4) for a in range(3))
def direct_jet(expr,ds):
    for mu in reversed(ds): expr=s.diff(expr,x[mu])
    return s.expand(expr.subs(dict.fromkeys(x,0)))
@lru_cache(None)
def pot(mu,a,ds):
    return sum(direct_jet(B[nu][mu][a],ds[:i]+ds[i+1:]) for i,nu in enumerate(ds))/s.Integer(len(ds)+1)
def full_pot(mu):
    return lambda a,ds:pot(mu,a,ds)
def bjet(mu,nu):return lambda a,ds:direct_jet(B[mu][nu][a],ds)
def xjet(a,ds):return direct_jet(X[a],ds)
def prod(A,B,a,b,ds):
    # Literal reverse-list leibniz, inner derivative first, append to tails.
    def go(r,A,B):
        if not r:return A(())*B(())
        mu,*tail=r
        return go(tail,lambda L:A(L+(mu,)),B)+go(tail,A,lambda L:B(L+(mu,)))
    return go(list(reversed(ds)),lambda L:A(a,L),lambda L:B(b,L))
def cjet(A,B,a,ds):
    i,j=[(1,2),(2,0),(0,1)][a]
    return prod(A,B,i,j,ds)-prod(A,B,j,i,ds)
def F(mu,nu):
    return lambda a,ds:bjet(mu,nu)(a,ds)+cjet(full_pot(mu),full_pot(nu),a,ds)
def D(mu,V):
    return lambda a,ds:V(a,ds+(mu,))+cjet(full_pot(mu),V,a,ds)
def direct_D(mu,V):return [s.expand(a+b) for a,b in zip(diff(V,mu),cross(A[mu],V))]
def fold(ds,V,DF):
    for mu in reversed(ds):V=DF(mu,V)
    return V
for ds in [(),(0,),(1,1),(2,0),(3,2,1),(0,0,1)]:
    for mu in range(4):
        for a in range(3): assert pot(mu,a,ds)==direct_jet(A[mu][a],ds)
    for mu,nu in [(0,1),(2,3)]:
        f=[s.expand(a+b) for a,b in zip(B[mu][nu],cross(A[mu],A[nu]))]
        for a in range(3): assert F(mu,nu)(a,ds)==direct_jet(f[a],ds)
    Y=fold(ds,xjet,D); direct=fold(ds,X,direct_D)
    for a in range(3):assert Y(a,())==direct_jet(direct[a],())
# A novel term is mandatory at second covariant derivative.
mu,nu=0,1
res=[D(mu,D(nu,xjet))(a,())-direct_jet(X[a],(mu,nu)) for a in range(3)]
rhs=cross([direct_jet(v,())/2 for v in B[mu][nu]],[direct_jet(v,()) for v in X])
assert res==rhs and any(v!=0 for v in res)
print("PASS radial A jet formula, B=dA, full F, repeated/mixed covariant derivatives through order3; nonzero D0D1 X correction =",res)
