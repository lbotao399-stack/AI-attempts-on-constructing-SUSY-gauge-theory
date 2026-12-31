#!/usr/bin/env python3
"""Finite nonabelian radial gauge elimination, exact SU(2) matrix jets.
Checks the all-weight algebraic gauge elimination recipe at bounded order."""
import sympy as s
from random import Random
rng=Random(313); x=s.symbols('x0:2',real=True); I=s.I
T=[-I*s.Matrix([[0,1],[1,0]])/2,-I*s.Matrix([[0,-I],[I,0]])/2,-I*s.diag(1,-1)/2]
E=s.eye(2); Z=s.zeros(2); N=2; CUT=N+2
def trscalar(f,m=CUT):
 return s.Poly(s.expand(f),*x).as_expr() if f==0 else s.Poly(s.expand(f),*x).from_dict({p:c for p,c in s.Poly(s.expand(f),*x).terms() if sum(p)<=m},*x).as_expr()
def tr(M,m=CUT):return M.applyfunc(lambda f:trscalar(f,m))
def hom(M,m):return tr(M,m)-tr(M,m-1)
def mul(A,B,m=CUT):return tr(A*B,m)
def bracket(A,B,m=CUT):return tr(A*B-B*A,m)
def diff(A,mu):return A.diff(x[mu])
def field():
 return sum((t*(rng.randint(-2,2)+sum(rng.randint(-2,2)*u for u in x)+rng.randint(-1,1)*x[0]*x[1]) for t in T),Z)
A=[field() for _ in range(2)]; X=field()
origA=[v.copy() for v in A]; origX=X.copy()
def exptr(phi):
 out=E; p=E
 for j in range(1,CUT+1):
  p=mul(p,phi)
  out=tr(out+p/s.factorial(j))
 return out
for m in range(N+1):
 radial=sum((x[mu]*A[mu] for mu in range(2)),Z)
 phi=hom(radial,m+1)/s.Integer(m+1)
 g=exptr(phi); h=exptr(-phi)
 assert tr(g*h-E)==Z
 assert tr(g.conjugate().T*g-E)==Z
 A=[tr(mul(mul(g,A[mu]),h)-mul(diff(g,mu),h)) for mu in range(2)]
 X=mul(mul(g,X),h)
 assert tr(sum((x[mu]*A[mu] for mu in range(2)),Z),m+1)==Z
# Exactly radial Taylor polynomial through degree N.
A=[tr(a,N) for a in A]; X=tr(X,N)
assert tr(sum((x[mu]*A[mu] for mu in range(2)),Z),N+1)==Z
assert all(s.expand(v)==0 for v in sum((x[mu]*A[mu] for mu in range(2)),Z))
def F(A,i,j):return tr(diff(A[j],i)-diff(A[i],j)+bracket(A[i],A[j]))
def D(A,mu,V):return tr(diff(V,mu)+bracket(A[mu],V))
def at0(M):return M.subs(dict.fromkeys(x,0))
for i in range(2):
 for j in range(2):
  assert at0(F(A,i,j))==at0(F(origA,i,j))
  assert at0(D(A,i,D(A,j,X)))==at0(D(origA,i,D(origA,j,origX)))
  for k in range(2):
   assert at0(D(A,k,F(A,i,j)))==at0(D(origA,k,F(origA,i,j)))
assert at0(X)==at0(origX)
print('PASS active two-plane finite SU(2) radial elimination through order2: exact truncated exp/inverse/unitarity, radial Taylor polynomial, all F, DF, X, D²X origin values preserved.')
