"""Exact matched-path, adaptive proposal, zero and strong-gate checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys
P=Path(sys.argv[1])
for f,h in [('replica_seam151.md','c19ba555723f149a20d7c32ae2a0d05fbd909601'),('smeared_transmission_referee152.md','ac46579771a295793188ec3d834a920f7d89fb13')]:
 b=(P/f).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
sgn=(-1,1); mid=list(product(sgn,repeat=2))
cases=0
for l,d,zero in product((F(0),F(2,7),F(-1,4)),(F(9,10),F(1,4)),(False,True)):
 def midw(h):return (1+l*h[0]*h[1])*(not zero or h!=(-1,-1))
 def left(x,h):return 1+d*x*h[0]
 def right(h,y):return 1+d*h[1]*y
 def calc(x,m,n,y):
  a,b=left(x[0],m)*left(x[1],n),left(x[0],n)*left(x[1],m)
  c,e=right(m,y[0])*right(n,y[1]),right(m,y[1])*right(n,y[0])
  D=(a+b)*(c+e)*midw(m)*midw(n)
  return D,(a-b)*(c-e)/((a+b)*(c+e))
 def prob(m,n):
  # Invariant under full middle swap and endpoint relabeling, may change under partial swap.
  p=F(1,5) if m[0]*m[1]+n[0]*n[1]==0 else F(4,5)
  return [p,1-p] # exchange p or no exchange
 covold=covnew=covdirect=abso=absn=gateold=gatenew=F(0)
 char=0
 for x,y in product(product(sgn,repeat=2),repeat=2):
  for m,n in product(mid,repeat=2):
   D,L=calc(x,m,n,y)
   if not D:continue
   raw=left(x[0],m)*left(x[1],n)*right(m,y[0])*right(n,y[1])*midw(m)*midw(n)
   contrast=(x[0]-x[1])*(y[0]-y[1])
   covdirect+=raw*contrast;covold+=raw*contrast*L;abso+=raw*abs(L)
   for k,p0 in enumerate(prob(m,n)):
    mm,nn=((n[0],m[1]),(m[0],n[1])) if k==0 else (m,n)
    Dp,Lp=calc(x,mm,nn,y)
    a,b=D*p0,Dp*prob(mm,nn)[k]
    U=(a*L+b*Lp)/(a+b)
    assert (a*abs(L)+b*abs(Lp))/(a+b)-abs(U)==(2*min(a*abs(L),b*abs(Lp))/(a+b) if L*Lp<0 else 0)
    covnew+=p0*raw*contrast*U;absn+=p0*raw*abs(U)
    gate=min(abs(L),abs(Lp))>=F(1,4) and abs(U)<=F(1,2)
    gateold+=p0*raw*contrast*gate;gatenew+=p0*raw*contrast*U*gate
    if not zero and x[0]!=x[1] and y[0]!=y[1] and m[0]!=n[0] and m[1]!=n[1] and k==0:
     assert Lp==-L and abs((D*L+Dp*Lp)/(D+Dp))==abs(L)*2*abs(l)/(1+l*l)
     char+=1
 assert covold==covdirect==covnew and absn<=abso and gateold==gatenew
 assert zero or char>0
 cases+=1
# Actual SU(2) quaternion subgroup for gauge-relative frame involution and equivariance.
tab=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1));G=(-4,-3,-2,-1,1,2,3,4)
def mul(a,b):return (1 if a*b>0 else -1)*tab[abs(a)-1][abs(b)-1]
def inv(a):return a if abs(a)==1 else -a
def tr(a,b,c):return mul(mul(a,b),inv(c))
def A(a,b,h,t):return tr(h,b,t),tr(inv(h),a,inv(t))
cnt=0
for a,b,h,t in product(G,repeat=4):
 aa,bb=A(a,b,h,t)
 assert A(aa,bb,h,t)==(a,b) and A(b,a,inv(h),inv(t))==(bb,aa)
 for ga,gb,sa,sb in [(2,3,4,-2),(-4,1,3,2)]:
  assert A(tr(ga,a,sa),tr(gb,b,sb),tr(ga,h,gb),tr(sa,t,sb))==(tr(ga,aa,sa),tr(gb,bb,sb))
 cnt+=1
print(cases,'normalized finite path laws incl. hard zeros, adaptive reverse weights, invariant gates; Q8',cnt,'frame fixtures; all passed')
