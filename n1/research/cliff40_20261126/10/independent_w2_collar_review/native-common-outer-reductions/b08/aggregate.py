"""Mechanical wrapper for externally certified actual original outer quantity, not an integrator."""
from fractions import Fraction as F
from math import isqrt
def cap_factor(Klo,Khi,Vs=18**3):
 if not all(isinstance(k,int) for k in (Klo,Khi)) or not (0<=Klo<=Khi<Vs):
  raise ValueError("bad earlier independent-of-selected-link count")
 return F(Vs,1+Khi),F(Vs,1+Klo)
def sqrtu(z):
 d=10**20;return F(isqrt((z*d*d).__floor__())+1,d)
def dot_interval(fhat,mhat,eps_f,eps_m):
 f,m=tuple(map(F,fhat)),tuple(map(F,mhat)); a,b=F(eps_f),F(eps_m)
 if len(f)!=len(m) or a<0 or b<0:raise ValueError("invalid harmonic certificate")
 C=sum(x*y for x,y in zip(f,m))
 e=a*sqrtu(sum(x*x for x in m))+b*sqrtu(sum(x*x for x in f))+a*b
 return C-e,C+e
def tests(mu0):
 r=F('.99'); k=(r**4+r**-4)/(r**3+r**-3)-1
 mu0=F(mu0); a=2-2*k+4*mu0; b=k*k-2*mu0*mu0
 # Order (Z,A4,A5,A6); no division by claimed Z.
 return [[1,0,0,0],[0,0,0,1],[0,0,1,-(1+k)],[0,-1,a,1-a+b]]
def aggregate(cells):
 """One row per effective certificate linear form; each column is an externally bounded cell tuple."""
 ans=[]
 for row in cells:
  ll=hh=F(0)
  for f,m,ef,em,wl,wh in row:
   wl,wh=F(wl),F(wh)
   if not 0<=wl<=wh:raise ValueError("cell Haar/exterior scale must be nonnegative")
   L,H=dot_interval(f,m,ef,em)
   d=[x*y for x in (L,H) for y in (wl,wh)]
   ll+=min(d);hh+=max(d)
  ans.append((str(ll),str(hh)))
 return ans,len(ans)==4 and all(F(q[0])>0 for q in ans)
if __name__=='__main__':
 from itertools import product
 for mask in product((0,1),repeat=5):
  s=sum(mask)
  assert sum(F(v,s) for v in mask) == 1 if s else sum(mask)==0
 assert cap_factor(10,20)==(F(5832,21),F(5832,11))
 assert aggregate([[([1],[1],0,0,1,1)]]*4)[1]
 assert not aggregate([[([1],[1],2,0,1,1)]]*4)[1]
 p=tests(F('.487'));v=[1,F('2.215'),F('1.487'),1]
 assert all(sum(x*y for x,y in zip(row,v))>0 for row in p)
 from port import pf,compressed
 import numpy as np
 J=np.array([[0.,1.],[-1.,0.]])
 # True one-port singular update, nonzero oriented bordered cofactor. This checks sign conventions only.
 G=-J; B=-J; H=-J; cc=-J
 assert pf(compressed(G,B))==0
 assert pf(compressed(G,B,H,cc))==1  # Pf([[0,I],[-I,0]])=-1 for port rank2 only
 # Dividing by the auxiliary Pf -1 gives actual physical -1 for this orientation, even at singular variable link.
 print("Exact shared harmonic interval algebra; singular variable-link oriented cofactor regression, no ambient evidence")
