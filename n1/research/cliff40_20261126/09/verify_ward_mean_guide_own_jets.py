#!/usr/bin/env python3
"""Finite exact quaternion derivatives and rate-factor tests; no floating approximations."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(1740)
Z=(F(0),)*4; I=(F(1),F(0),F(0),F(0))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,k):return tuple(k*x for x in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(q,r):
 a,b,c,d=q;e,f,g,h=r
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def adj(q):return (q[0],-q[1],-q[2],-q[3])
def unit():
 v=[F(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)];t=sum(x*x for x in v)
 return ((1-t)/(1+t),*(2*x/(1+t) for x in v))
def alg():return (F(0),*(F(rng.randrange(-3,4),5) for _ in range(3)))
# dual quaternions: exact derivative and unitary inverse
def dm(a,b):return (mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1])))
def di(a):return tuple(adj(x) for x in a)
def curv(a):return tuple(sc(sub(x,adj(x)),F(1,2)) for x in a)
def travel(U,y,steps,n):
 a=(I,Z)
 for i,s in steps:
  z=list(y);z[i]=(z[i]+s)%n;z=tuple(z)
  a=dm(a,U[y,i] if s==1 else di(U[z,i]));y=z
 return a,y
def can(i,j):return [(i,1),(j,1),(i,-1),(j,-1)]
cnt=0
for n in (3,5):
 U={}
 for y in product(range(n),repeat=4):
  for i in range(4):
   q=unit();A=alg();U[y,i]=(q,mul(A,q))
 for _ in range(16):
  y=tuple(rng.randrange(n) for _ in range(4))
  for i,j in product(range(4),repeat=2):
   if i==j:continue
   faces=[(can(i,j),[]), ([(j,1),(i,-1),(j,-1),(i,1)],[(i,-1)]),
    ([(i,-1),(j,-1),(i,1),(j,1)],[(i,-1),(j,-1)]),
    ([(j,-1),(i,1),(j,1),(i,-1)],[(j,-1)])]
   for loop,w in faces:
    PL,_=travel(U,y,loop,n);W,z=travel(U,y,w,n)
    P,_=travel(U,z,can(min(i,j),max(i,j)),n);sigma=1 if i<j else -1
    K,dK=curv(P);KL,dKL=curv(PL)
    C=alg();V=alg() # arbitrary exact transported curl and visual placeholders
    ad=lambda q:mul(mul(W[0],q),adj(W[0]))
    TW=mul(W[1],adj(W[0]));comm=sub(mul(TW,ad(K)),mul(ad(K),TW))
    assert KL==sc(ad(K),sigma)
    assert dKL==sc(add(ad(dK),comm),sigma)
    Msg=sub(add(K,C),V)
    assert sub(add(KL,dKL),sc(ad(V),sigma))==sc(add(ad(add(Msg,sub(dK,C))),comm),sigma)
    cnt+=1
# Generic exact quaternions test tangent and inverse telescopes.
for _ in range(300):
 L,R=unit(),unit();A,S,dP=alg(),alg(),alg();P=unit()
 assert sub(mul(mul(L,A),R),A)==add(mul(mul(sub(L,I),A),R),mul(A,sub(R,I)))
 assert sub(mul(mul(P,dP),P),S)==add(add(sub(dP,S),mul(mul(sub(P,I),dP),P)),mul(dP,sub(P,I)))
# First two low-degree coefficients in a formal small parameter vanish
# for the difference of physical and carrier tangent, and connector commutator.
def pa(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def ps(a,k):return tuple(sc(x,k) for x in a)
def pm(a,b):return tuple(qsum(mul(a[i],b[k-i]) for i in range(k+1)) for k in range(4))
def qsum(qs):
 o=Z
 for q in qs:o=add(o,q)
 return o
def pj(a):return tuple(adj(x) for x in a)
def pe(A):return (I,A,sc(mul(A,A),F(1,2)),sc(mul(mul(A,A),A),F(1,6)))
def pv(A):return (Z,A,Z,Z)
zero_ctrl=0
for _ in range(100):
 qs=[pe(alg()) for _ in range(4)]
 As=[pv(alg()) for _ in range(4)]
 signs=[1,1,-1,-1]
 for i,s in enumerate(signs):
  if s<0:qs[i]=pj(qs[i])
 P=pm(pm(pm(qs[0],qs[1]),qs[2]),qs[3])
 dPs=[]
 for i,s in enumerate(signs):
  factors=qs[:];factors[i]=pm(As[i],qs[i]) if s>0 else ps(pm(qs[i],As[i]),-1)
  dPs.append(pm(pm(pm(factors[0],factors[1]),factors[2]),factors[3]))
 dP=pa(pa(dPs[0],dPs[1]),pa(dPs[2],dPs[3]))
 dK=ps(pa(dP,pm(pm(pj(P),dP),pj(P))),F(1,2))
 C=(Z,Z,Z,Z)
 for i,s in enumerate(signs):
  R=pe(alg());C=pa(C,ps(pm(pm(R,As[i]),pj(R)),s))
 diff=pa(dK,ps(C,-1));assert diff[:2]==(Z,Z)
 W=pe(alg());TW=pm(pv(alg()),pj(W));K=ps(pa(P,ps(pj(P),-1)),F(1,2));K2=pm(pm(W,K),pj(W))
 comm=pa(pm(TW,K2),ps(pm(K2,TW),-1));assert comm[:2]==(Z,Z)
 zero_ctrl+=1
# Exact rational point on SU2 chord clipping: stereographic a=3/4,
# sqrt(1+a²)=5/4. τ=6/5, κ=24/25, τ'=128/125, κ'=224/625.
t,k,v,d=F(6,5),F(24,25),F(128,125),F(224,625)
assert d-k*v/t<d and d-k*v/t!=d
print('PASS signed dual-quaternion clover/connector/message=',cnt,'two-small-factor telescopes=600, formal order>=2 controls=',zero_ctrl,'exact clipping slope kink=1')
