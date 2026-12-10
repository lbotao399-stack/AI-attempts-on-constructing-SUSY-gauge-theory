#!/usr/bin/env python3
"""Exact finite algebra of original SU(2) two-sided electric clover, not a uniform measure proof."""
from fractions import Fraction as Q
from random import Random
import sympy as S
rng=Random(114003)
one=(Q(1),Q(0),Q(0),Q(0))
def inv(A): return (A[0],-A[1],-A[2],-A[3])
def mul(A,B):
 w,x,y,z=A; t,p,q,r=B
 return (w*t-x*p-y*q-z*r,w*p+x*t+y*r-z*q,w*q+y*t+z*p-x*r,w*r+z*t+x*q-y*p)
def chain(*L):
 out=one
 for x in L: out=mul(out,x)
 return out
def unit():
 v=[rng.randrange(-3,4) for i in range(3)]; d=1+sum(t*t for t in v)
 return (Q(2-d,d),*(Q(2*t,d) for t in v))
def Tg(a):return tuple(Q(int(j==a+1),2) for j in range(4))
def scaled_grad(h,g,inc,a):
 return (chain(h,Tg(a),inv(g)) if inc else chain(Tg(a),h,inv(g)))[0]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
# At center x, for each axis use spatial outgoing e=(x,i), incoming e=(x-i,i).
# Produce raw paths first, before temporal gauge; explicitly transform back to
# reference at the three clock levels and four surrounding spatial sites.
nface=nsame=0
for it in range(24):
 beta=Q(rng.randint(1,30),rng.randint(1,5))
 # time -1,0,1; spatial vertices x, +/- unit_i for i=0,1
 G={(t,v):unit() for t in (-1,0,1) for v in range(5)}
 U={(t,i,e):unit() for t in (-1,0,1) for i in range(2) for e in (0,1)}
 def gl(t,i,e):
  a,b=(0,1+2*i) if not e else (2+2*i,0)
  return chain(G[t,a],U[t,i,e],inv(G[t,b]))
 def tm(t,v):return mul(G[t,v],inv(G[t+1,v]))
 allmarks={}; allg={}
 for i in range(2):
  for e in (0,1):
   # four ordered clovers (+tau,+i), (+i,-tau), (-tau,-i), (-i,+tau)
   for lo in (-1,0):
    hi=lo+1; g=U[lo,i,e]; h=U[hi,i,e]
    if not e and lo==0: path=chain(tm(0,0),gl(1,i,e),inv(tm(0,1+2*i)),inv(gl(0,i,e)))
    elif not e: path=chain(gl(0,i,e),inv(tm(-1,1+2*i)),inv(gl(-1,i,e)),tm(-1,0))
    elif lo==-1: path=chain(inv(tm(-1,0)),inv(gl(-1,i,e)),tm(-1,2+2*i),gl(0,i,e))
    else: path=chain(inv(gl(0,i,e)),tm(0,2+2*i),gl(1,i,e),inv(tm(0,0)))
    u=chain(inv(G[0,0]),path,G[0,0])
    assert u==(mul(inv(g),h) if e else mul(h,inv(g)))
    fv=tuple(v/2 for v in u[1:]); dg=tuple(scaled_grad(h,g,e,a) for a in range(3))
    assert all(x==-y for x,y in zip(fv,dg))
    assert all(chain(Tg(a),Tg(a),u)[0]==-u[0]/4 for a in range(3))
    allmarks[i,e,lo]=fv;allg[i,e,lo]=dg
    nface+=1
 for i in range(2):
  for j in range(2):
   for lo in (-1,0):
    lhs=rhs=Q(0)
    for e in (0,1):
     for f in (0,1):
      fi=allmarks[i,e,lo];fj=allmarks[j,f,lo]
      lhs+=beta*dot(fi,fj)/4
      sec=beta**2*dot(allg[i,e,lo],allg[j,f,lo])
      if (i,e)==(j,f):
       t=mul(U[lo+1,i,e],inv(U[lo,i,e]))[0]
       sec-=3*beta*t/4; rhs+=3*t/16
      rhs+=sec/(4*beta)
    assert lhs==rhs;nsame+=1
# SU(2) spin-one x spin-one singlet plus trivial sector; physical trace;
# every matched-color pair commutes but neither colored derivative preserves singlet.
def comm(a,b):return a*b-b*a
Z3=S.zeros(3); I3=S.eye(3); zz=S.zeros(1); I=S.eye(10)
L=[]
for a in range(3):
 d=S.zeros(3);d[(a+1)%3,(a+2)%3]=-1;d[(a+2)%3,(a+1)%3]=1;L.append(d)
P=[S.diag(S.kronecker_product(d,I3),zz) for d in L]
Qq=[S.diag(S.kronecker_product(I3,d),zz) for d in L]
s=S.Matrix([int(i in (0,4,8)) for i in range(10)]);vac=S.Matrix([int(i==9) for i in range(10)])
Pi=s*s.T/3+vac*vac.T
U=sum((p*q for p,q in zip(P,Qq)),S.zeros(10))
assert comm(U,Pi).is_zero_matrix and any(not comm(p,Pi).is_zero_matrix for p in P)
assert all(comm(p+q,U).is_zero_matrix for p,q in zip(P,Qq))
nthermal=n2=0
for it in range(8):
 J=I+S.Rational(it+1,8)*s*vac.T
 kh=S.diag(*([S.Integer(2)]*9+[S.Integer(3)]));C=J*J.T;Y=J.T*kh;X=Y.T*Y;T=Y*Y.T
 assert comm(C,Pi).is_zero_matrix
 for D,E in ((P,Qq),(Qq,P),(P,P)):
  A=sum((p*q for p,q in zip(D,E)),S.zeros(10))
  both=A*C+C*A+sum((p*C*q+q*C*p for p,q in zip(D,E)),S.zeros(10))
  residual=sum((comm(p,comm(q,C)) for p,q in zip(D,E)),S.zeros(10))
  assert both==2*(A*C+C*A)-residual
  assert kh*both*kh==2*(A*X+X*A)-kh*residual*kh
  n2+=1
 f=U/3;rel=J.inv()*f*J;b=(rel+rel.T)/2;c=(rel-rel.T)/2
 R=4*c**2+2*comm(b,c)
 for n in (2,3,4):
  cost=S.trace(Pi*X**(n-1)*comm(f,comm(f,X)))
  assert cost==S.trace(Pi*T**n*R)>=0
  assert cost<=2*S.trace(Pi*T**n*comm(b,c))
  nthermal+=1
print(f"PASS {nface} rational SU(2) endpoint-gauge clovers/derivatives; {nsame} cut pairs incl trace correction; {n2} two-sided Fock/site-matrix placement tests, {nthermal} invariant spin-one-singlet thermal f-sums")
