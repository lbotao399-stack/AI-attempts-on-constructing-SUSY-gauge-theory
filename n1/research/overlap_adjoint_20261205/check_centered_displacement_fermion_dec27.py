"""Exact fixed-gauge centered fermion-displacement normal-order check.
Tests the K-only part, including saturated singular fixtures, no interacting integral.
Run alongside check_local_axial_majorana.py.
"""
import runpy
from pathlib import Path
from fractions import Fraction as F
m=runpy.run_path(str(Path(__file__).with_name('check_local_axial_majorana.py')))
mm,add,scale,T,diag,tr,comm,quad,expA,wedge,combine,sourcecoef,bitlist,sign=[m[x] for x in ('mm','add','scale','T','diag','tr','comm','quad','expA','wedge','combine','sourcecoef','bitlist','sign')]
def block(a,b,c,d):return [u+v for u,v in zip(a,b)]+[u+v for u,v in zip(c,d)]
def left(p,j):
 out={}
 for w,c in p.items():
  if w>>j&1:out[w^(1<<j)]=c*(-1)**(w&((1<<j)-1)).bit_count()
 return out
def scaleP(p,c):return {w:c*v for w,v in p.items()}
def integ(E,W,n):return sum(c*E.get(((1<<n)-1)^w,F(0))*sign(w,((1<<n)-1)^w) for w,c in W.items())
count=0
gauge_count=0
for kind in ('mixed2','mixed4','zero'):
 D,C,G,S=m['real_block_projector'](kind);n=len(D);Z=diag([0]*n)
 A=block(mm(C,D),Z,Z,scale(-1,C));E=expA(A);den=m['expA'](scale(-1,C)).get((1<<n)-1,F(0))
 Xi={}
 for w in range(1<<n):
  q={0:F(1)}
  for i in bitlist(w): q=wedge(q,{1<<i:F(1),1<<(n+i):F(1)})
  Xi[w]=q
 def omega(P):
  return sum(c*(-1)**(w.bit_count()//2)*integ(E,Xi[w],2*n)/den for w,c in P.items() if w.bit_count()%2==0)
 for fac in (F(1),F(3,7),F(-2,3)):
  K=diag([0]*n)
  for off in (0,4):
   for j in (0,1):
    K[off+j][off+j+2]=fac;K[off+j+2][off+j]=-fac
  # anti-Hermitian C-compatible site tangent; actual source transform KX.
  assert add(mm(T(K),C),mm(C,K))==Z and tr(K)==0
  M=scale(-1,comm(K,D)); assert T(mm(C,M))==scale(-1,mm(C,M))
  L=mm(M,scale(-1,C)); Aop=combine(quad(mm(C,M)),{0:-tr(M)/2})
  for w in range(1<<n):
   W={w:F(1)};rhs={}
   for l in range(n):
    rhs=combine(rhs,wedge({1<<j:K[l][j]-M[l][j] for j in range(n) if K[l][j]-M[l][j]},left(W,l)))
    for j in range(n):
     if L[l][j]: rhs=combine(rhs,scaleP(left(left(W,j),l),L[l][j]/2))
   a=omega(wedge(Aop,W));b=omega(rhs)
   assert a==b,(kind,fac,w,a,b)
   count+=1

 # Independently check the actual differentiated quadratic centered source
 # before Haar integration, including nonzero trace tangents.
 for M in (diag([1]*n),diag([1,1,-2,-2,3,3,-1,-1]),comm(K,D)):
  assert T(mm(C,M))==scale(-1,mm(C,M))
  Lm=mm(M,scale(-1,C));Aop=combine(quad(mm(C,M)),{0:-tr(M)/2})
  dE=wedge(E,quad(mm(C,M))) # variation on lambda slots only
  for w in range(1<<n):
   W={w:F(1)};rhs=wedge(Aop,W)
   for l in range(n):
    rhs=combine(rhs,wedge({1<<j:M[l][j] for j in range(n) if M[l][j]},left(W,l)))
    for j in range(n):
     if Lm[l][j]:rhs=combine(rhs,scaleP(left(left(W,j),l),-Lm[l][j]/2))
   derivative=F(0) if w.bit_count()%2 else (-1)**(w.bit_count()//2)*integ(dE,Xi[w],2*n)/den
   assert -derivative==omega(rhs),(kind,w,derivative,omega(rhs))
   gauge_count+=1
 print(kind,'ok')
print("PASS",count,"exact centered K-only displacement coefficient identities; no Pf division")

print("PASS",gauge_count,"exact fixed-gauge D-tangent normal-order identities incl nonzero trace; no Pf division")
