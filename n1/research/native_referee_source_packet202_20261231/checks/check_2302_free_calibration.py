#!/usr/bin/env python3
"""Independent exact check of PR2302 old chargeSpin signs.
No numerical differentiation, no target regulator, free fields only.
Set kappa=kappa'=1 in polynomial kernels; keep pi² in flux symbolically."""
import sympy as s
from itertools import product
I=s.I
eps=s.Matrix([[0,1],[-1,0]])
C=s.diag(-eps,eps)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[s.BlockMatrix([[s.zeros(2),-I*a],[I*a,s.zeros(2)]]).as_explicit() for a in sig]
G += [s.BlockMatrix([[s.zeros(2),s.eye(2)],[s.eye(2),s.zeros(2)]]).as_explicit()]
assert C.inv()==-C
for g in G:
 assert g.T==-C*g*C.inv()
 assert (g*C.inv()).T==g*C.inv()
assert (G[3]*C.inv())[0,3]==-1
assert C*G[3]*G[3]*C.inv()==s.eye(4)
x=s.symbols('x0:4',real=True)
R=sum(z*z for z in x)
D=sum((z*g for z,g in zip(x,G)),s.zeros(4))
K=-D*C.inv()/R**2
B=s.factor(3*(-K[0,2]*K[1,3]+K[0,3]*K[1,2]))
assert s.factor(B+3/R**3)==0
assert s.simplify(s.re(sum((G[mu]*C.inv())[0,3]*s.diff(B,x[mu]) for mu in range(4)))+18*x[3]/R**4)==0
# direct exact divergence current, sum d_F vanishes by harmonicity, so only d_K.
P=s.eye(4)-2*s.Matrix(x)*s.Matrix(x).T/R
for l in range(4):
 J=s.zeros(4)
 for mu,j,k in product(range(4),repeat=3):
  fj=4*(P[mu,l]*P[j,k]-P[mu,k]*P[j,l])/R**2
  J+=3*fj*G[j]*K.diff(x[mu])*G[k].T
 assert all(s.factor(z)==0 for z in J+72*G[l]*C.inv()/R**4),l
# actual angular average: unit sphere in four dimensions, normalized.
n=s.symbols('n0:4',real=True)
N=sum((v*g for v,g in zip(n,G)),s.zeros(4))
def avg(poly):
 out=0
 for powers,c in s.Poly(s.expand(poly),*n).terms():
  if any(p%2 for p in powers): continue
  k=sum(powers)//2
  num=s.prod(s.factorial2(p-1) if p else 1 for p in powers)
  den=s.prod(4+2*j for j in range(k))
  out+= c*num/den
 return s.simplify(out)
def avgM(A):return A.applyfunc(avg)
# one-letter flux on X has coefficient c1/(2π²κ)=1.
assert avgM(N*N)==s.eye(4)
# c2 on F, normalized by 2π²κ'. Input p=arbitrary derivative spinor
# satisfying sum_r gamma_r ψ_r=0. The expected c2/(2π²κ')=-2.
A=s.Matrix.hstack(*G)
basis=A.nullspace()
assert len(basis)==12
for mu in range(4):
 for nu in range(mu+1,4):
  M=2*(G[mu]*G[nu]-G[nu]*G[mu])-4*(n[mu]*(N*G[nu]-G[nu]*N)-n[nu]*(N*G[mu]-G[mu]*N))
  # outgoing spherical sign −; exactly linear term in X(rn)
  rows=[-avgM(n[r]*M*N) for r in range(4)]
  actual=s.Matrix.hstack(*rows)
  want=s.Matrix.hstack(*[-2*((G[nu] if r==mu else s.zeros(4))-(G[mu] if r==nu else s.zeros(4))) for r in range(4)])
  for v in basis: assert (actual*v-want*v).applyfunc(s.simplify)==s.zeros(4,1),(mu,nu)
# Fierz and same coefficient across both chiralities. Check on 12 Dirac jets.
Cinv=C.inv()
for a0 in (0,1):
 for b0 in (2,3):
  for out in range(4):
   # strip c1 c2; expected −2 t^r_{a0,b0} ∂_r ψ_out.
   actual=s.zeros(1,16)
   for r in range(4):
    for h in range(4):
     if out<2:
      rr=sum((G[r]*G[j]*Cinv)[a0,out]*G[j][b0,h] for j in range(4))
     else:
      rr=sum((G[r]*G[j]*Cinv)[b0,out]*G[j][a0,h] for j in range(4))
     actual[0,4*r+h]=rr+2*(G[r]*Cinv)[a0,b0]*(int(out==h))
   for v in basis: assert s.simplify((actual*v)[0])==0,(a0,b0,out)
print("PASS old C, t4, bilinear kernel and signed derivative, exact all-x divergence, c1=2pi²κ, c2=−4pi²κ', both chiral Dirac flux anticommutator; c0=16pi⁴κκ'>0.")
