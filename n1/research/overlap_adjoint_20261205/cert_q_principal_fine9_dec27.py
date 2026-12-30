from pathlib import Path
"""Outward binary64 rectangle interval certificate for q' at principal k=2pi e0/9, profile e1.
All elementary rounding endpoints are nextafter outward; trig enclosures rational Taylor+Machin pi.
No BLAS or libm trig used in proof."""
import numpy as np, itertools as it, math, fractions as fr, sys,time
F=fr.Fraction
def atan_box(n,M=64):
 z=F(1,n);s=sum(((-1)**j*z**(2*j+1)/ (2*j+1) for j in range(M)),F(0))
 t=z**(2*M+1)/(2*M+1);return s,s+t
a,b=atan_box(5);c,d=atan_box(239);PI=(16*a-4*d,16*b-4*c)
def trig_box(k,den=18):
 n=(k+den)%(2*den)-den
 lo,hi=sorted([PI[0]*n/den,PI[1]*n/den]);x=(lo+hi)/2;rad=(hi-lo)/2
 cs=sum(((-1)**j*x**(2*j)/math.factorial(2*j) for j in range(40)),F(0))
 sn=sum(((-1)**j*x**(2*j+1)/math.factorial(2*j+1) for j in range(40)),F(0))
 r=F(4)**80/math.factorial(80)+rad
 return ((sn-r,sn+r),(cs-r,cs+r))
def down(a):return np.nextafter(a,-np.inf)
def up(a):return np.nextafter(a,np.inf)
class R:
 def __init__(s,lo,hi=None):s.lo=np.asarray(lo,dtype=float);s.hi=s.lo if hi is None else np.asarray(hi,dtype=float)
 def __getitem__(s,k):return R(s.lo[k],s.hi[k])
 def __neg__(s):return R(-s.hi,-s.lo)
 def __add__(s,t):
  if not isinstance(t,R):t=R(t)
  return R(down(s.lo+t.lo),up(s.hi+t.hi))
 __radd__=__add__
 def __sub__(s,t):return s+-t
 def __rsub__(s,t):return -s+t
 def __mul__(s,t):
  if not isinstance(t,R):t=R(t)
  a=s.lo*t.lo;b=s.lo*t.hi;c=s.hi*t.lo;d=s.hi*t.hi
  return R(down(np.minimum(np.minimum(a,b),np.minimum(c,d))),up(np.maximum(np.maximum(a,b),np.maximum(c,d))))
 __rmul__=__mul__
 def __truediv__(s,t):
  if not isinstance(t,R):t=R(t)
  assert np.all((t.lo>0)|(t.hi<0))
  return s*R(down(1/t.hi),up(1/t.lo))
 def sqrt(s):assert np.all(s.lo>=0);return R(down(np.sqrt(s.lo)),up(np.sqrt(s.hi)))
 def sq(s):
  a=s.lo*s.lo;b=s.hi*s.hi
  lo=np.where((s.lo<=0)&(s.hi>=0),0,down(np.minimum(a,b)))
  return R(lo,up(np.maximum(a,b)))
 def sum(s,axis=None):
  if axis is None:
   lo=s.lo.ravel();hi=s.hi.ravel();axis=0
  else:lo=s.lo;hi=s.hi
  # Pairwise addition with outward rounding, not library summation.
  lo=np.moveaxis(lo,axis,-1);hi=np.moveaxis(hi,axis,-1)
  while lo.shape[-1]>1:
   n=lo.shape[-1];m=n//2
   ll=down(lo[...,:2*m:2]+lo[...,1:2*m:2]);hh=up(hi[...,:2*m:2]+hi[...,1:2*m:2])
   if n%2:ll=np.concatenate([ll,lo[...,-1:]],axis=-1);hh=np.concatenate([hh,hi[...,-1:]],axis=-1)
   lo,hi=ll,hh
  return R(lo[...,0],hi[...,0])
class Z:
 def __init__(s,re,im=None):s.r=re if isinstance(re,R) else R(re);s.i=(im if isinstance(im,R) else R(im)) if im is not None else R(np.zeros_like(s.r.lo))
 @staticmethod
 def const(z):return Z(np.real(z),np.imag(z))
 def __getitem__(s,k):return Z(s.r[k],s.i[k])
 def __add__(s,t):
  if not isinstance(t,Z):t=Z(t)
  return Z(s.r+t.r,s.i+t.i)
 __radd__=__add__
 def __neg__(s):return Z(-s.r,-s.i)
 def __sub__(s,t):return s+-t
 def __mul__(s,t):
  if isinstance(t,R):return Z(s.r*t,s.i*t)
  if not isinstance(t,Z):t=Z.const(t)
  return Z(s.r*t.r-s.i*t.i,s.r*t.i+s.i*t.r)
 __rmul__=__mul__
 def __truediv__(s,t):return Z(s.r/t,s.i/t)
 def __matmul__(s,t):
  if not isinstance(t,Z):t=Z.const(t)
  n=s.r.lo.shape[-1];v=s[..., :,0,None]*t[...,0,None,:]
  for j in range(1,n):v=v+s[..., :,j,None]*t[...,j,None,:]
  return v
 def trace(s):
  return sum((s[...,j,j] for j in range(s.r.lo.shape[-1])),Z(0.))
 def sum(s):return Z(s.r.sum(),s.i.sum())
def box_float(pair):
 lo,hi=pair;return down(float(lo)),up(float(hi))
tabS=[];tabC=[]
for n in range(36):
 a,b=trig_box(n);tabS.append(box_float(a));tabC.append(box_float(b))
tabS=np.array(tabS);tabC=np.array(tabC)
def sin(n):v=tabS[n%36];return R(v[...,0],v[...,1])
def cos(n):v=tabC[n%36];return R(v[...,0],v[...,1])
import runpy
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')));G=m['G'];Gamma=m['Gamma'];I=m['I'];AX=1
# Complex Clifford constants all exactly 0, +/-1, +/-i.
Id=Z.const(I);Ga=Z.const(Gamma);gam=list(map(Z.const,G));jgam=list(map(Z.const,1j*G))
def spec(n,flag):
 c=cos(n);v=sin(n);w=3-c.sum(axis=1)
 e=(w.sq()+v.sq().sum(axis=1)).sqrt()
 H=Ga@(Id*w[:,None,None]+sum((jgam[i]*v[:,i,None,None] for i in range(4)),Z(0.)))
 S=H/e[:,None,None];E=[(Id-S)*.5,(Id+S)*.5]
 if not flag:return e,E,R(np.zeros(len(n))),[Z.const(np.zeros_like(H.r.lo))]*2
 ep=v[:,AX]*(w+c[:,AX])/e;Hp=Ga@(Id*v[:,AX,None,None]+jgam[AX]*c[:,AX,None,None]);Sp=Hp/e[:,None,None]-H*(ep/e.sq())[:,None,None]
 return e,E,ep,[Sp*(-.5),Sp*.5]
def vert(n,p,mu,scale):
 # angle units pi/18; p even integer vector, midpoint exact.
 a=n[:,mu]+p[mu]//2
 V=Ga@(gam[mu]*cos(a)[:,None,None]+Id*sin(a)[:,None,None]*(-1j))
 Vp=Z.const(np.zeros_like(V.r.lo)) if mu!=AX else Ga@(gam[mu]*(-sin(a))[:,None,None]+Id*cos(a)[:,None,None]*(-1j))*scale
 return V,Vp
def ordered(n,p,q,mu,nu,first):
 E=[spec(n+p+q,True),spec(n+q,not first),spec(n,False)]
 A,Ap=vert(n+q,p,mu,.5 if first else 1.);B,Bp=vert(n,q,nu,0. if first else .5)
 out=Z(0.)
 for r,s,t in it.product(range(2),repeat=3):
  bits=(r,s,t)
  if r==s==t:continue
  mn=1 if sum(bits)==1 else 0;j=bits.index(mn);u,v=[n for n in range(3)if n!=j]
  x=[E[n][0]*(2*bits[n]-1) for n in range(3)];xp=[E[n][2]*(2*bits[n]-1) for n in range(3)]
  d=R(2*(2*mn-1))/((x[j]-x[u])*(x[j]-x[v]))
  dp=-d*((xp[j]-xp[u])/(x[j]-x[u])+(xp[j]-xp[v])/(x[j]-x[v]))
  Eo,Em,Ei=[E[n][1][bits[n]] for n in range(3)];Eop,Emp,Eip=[E[n][3][bits[n]] for n in range(3)]
  A0=Eo@A@Em;B0=B@Ei;A1=Eop@A@Em+Eo@Ap@Em+Eo@A@Emp;B1=Bp@Ei+B@Eip
  out=out+((A0@B0).trace()*dp+(A1@B0).trace()*d+(A0@B1).trace()*d)
 return out.sum()
n=np.array(list(it.product(range(2,36,4),repeat=4)));p=np.array([4,0,0,0]);q=-p;ans=Z(0.)
for a in range(0,len(n),512):
 bb=n[a:a+512]
 # derivative q (P-k) and swapped ordered wave.
 ans=ans+ordered(bb,p,q,2,3,False)+ordered(bb,q,p,3,2,True)
 print('batch',a,'range',ans.r.lo,ans.r.hi,flush=True)
ans=ans/R(len(n)*3);print('CERT midpoint Q23 = i*D/L. Re D/L interval',ans.r.lo,ans.r.hi,'Im D/L interval',ans.i.lo,ans.i.hi,flush=True)
assert ans.r.hi<0 and ans.r.lo>-.010
np.savez('cert_q_principal_fine9_bounds_dec27.npz',real=[ans.r.lo,ans.r.hi],imag=[ans.i.lo,ans.i.hi])
