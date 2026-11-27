from pathlib import Path
import sys
import hashlib
folder = Path(__file__).resolve().parent
dependency = folder / "verify_c15_native_root_faces.py"
assert hashlib.sha256(dependency.read_bytes()).hexdigest() == "eaabadc5d2d6c6358d08c1aa44c24341d8deaec7f7e217adc7702c39672bb26d"
sys.path.insert(0, str(folder))
from verify_c15_native_root_faces import *
import numpy as np
from fractions import Fraction as F
S=2**26
def fl(n,d):return n*S//d
def sqrtfl(n,d):
    z=isqrt((abs(n)*S)**2//d)
    return z if n>=0 else -z-1
@lru_cache(None)
def deg12(cc):
  v=[0]*4
  for k,w in cc:v[k%4]+=w
  a,b=v[0]-v[2],v[1]-v[3]; d=a*a+b*b
  assert 4*d!=W0**2
  if 4*d>W0**2:return (sqrtfl(a,d),sqrtfl(b,d),fl(a*a-b*b,d),fl(2*a*b,d))
  return fl(a,W0),fl(b,W0),fl(v[0]+v[2]-v[1]-v[3],W0),0
def fd(a,b,c,d):return (a*c-b*d)//S,(a*d+b*c)//S
def sm(z):return (z.real,z.imag)
def v(vv,ax):return 1 if ax==1 and CENTERS[vv] in ((0,0,0,0),(3,0,0,0)) else 0
def neg(A): return (A[0],-A[1])
def rot(A,n):
    a,b=A
    return ((a,b),(-b,a),(-a,-b),(b,-a))[n%4]
def weights(i):
    return np.array([fl(p,T) for _,p in classes(Ds[i])],dtype=np.int64)
L={}
E=[]
for u,ax in product(range(16),range(4)):
  h=cb(u,ax)
  if u>h:continue
  A=edges(u,ax); B=edges(h,ax)
  forward=v(u,ax); backward=v(h,ax)
  shift=int(ax==0) # actual anchor forward T only in time
  ff=[[deg12(c) for c in row] for row in A]; bb=[[deg12(c) for c in row] for row in B]
  d0=[];d1=[];s4=[];mp=[];mm=[]
  for i in range(58):
    x=[];y=[];c4=[];pp=[];pm=[]
    for j in range(58):
      af=ff[i][j]; ar=bb[j][i]
      f=rot(af[:2],shift); r=tuple(ar[:2])
      F2=rot(af[2:],2*shift); R2=tuple(ar[2:])
      p1=fd(*f,*r); p2=fd(*F2,*R2)
      mr=rot(p1,-forward-backward)[0]
      mrr=rot(neg(p1),-forward-backward)[0]
      x.append(2*S+2*mr);y.append(2*S+2*mrr)
      q=(S+p2[0])//2
      if forward+backward==0:c4.append((4*S+8*p1[0]+4*q)//8)
      else:c4.append(S//2+(S-q)//6)
      c=rot(neg(f),forward);d=rot(r,-backward);pp.append((c[0]+d[0],c[1]+d[1]))
      c=rot(f,forward);d=rot(neg(r),-backward);pm.append((c[0]+d[0],c[1]+d[1]))
    d0.append(x);d1.append(y);s4.append(c4);mp.append(pp);mm.append(pm)
  arr=lambda a:np.asarray(a,dtype=np.int64)
  D=np.array((d0,d1),dtype=np.int64); H=arr(s4)
  M=(arr(mp),arr(mm))
  L[u,h]=M;L[h,u]=tuple(m.transpose(1,0,2)*np.array((1,-1)) for m in M)
  E.append((u,h,D,H))
assert len(E)==32
def wrow(a,p):return a@p//S
def mean(a,u,h):return int(weights(u)@wrow(a,weights(h))//S)
def cm(A,B):
   a,b=A[:,:,0],A[:,:,1];c,d=B[:,:,0],B[:,:,1]
   return np.stack(((a@c-b@d)//S,(a@d+b@c)//S),2)
def edge_weight(M,h):return M*weights(h)[None,:,None]//S
N4=sum(F(mean(H,u,h),S) for u,h,_,H in E)
D2={}; H2={}; DD={}
for u,h,D,H in E:
   for a,b,C in ((u,h,D),(h,u,D.transpose(0,2,1))):
      DD[a,b]=np.stack([wrow(C[i],weights(b)) for i in (0,1)])
   D2[u,h]=F(sum(mean(D[i],u,h) for i in (0,1)),8*S)
pair=F(0)
for (u,h,D,_),(v0,k,F_,_) in combinations(E,2):
   common={u,h}&{v0,k}
   if not common:pair+=D2[u,h]*D2[v0,k]
   else:
      x,=common;y,=({u,h}-{x});z,=({v0,k}-{x})
      A=DD[x,y];B=DD[x,z]
      pair+=F(sum(int(p)*(int(a+b)*int(c+d)+int(a)*int(c)+int(b)*int(d))
                  for p,a,b,c,d in zip(weights(x),*A,*B)),96*S**3)
cyc=F(0)
for a,b in combinations(range(4),2):
 for u in range(16):
  if cb(u,a)<u or cb(u,b)<u:continue
  v0=cb(u,a);w0=cb(v0,b);x=cb(u,b)
  ed=((u,v0),(v0,w0),(w0,x),(x,u))
  for i in (0,1):
    A,B,C,D=[edge_weight(L[l,r][i],r) for l,r in ed]
    X=cm(cm(cm(A,B),C),D)
    cyc+=F(2*int(np.trace(X[:,:,0])),S*256)
approx=N4+6*pair+24*cyc
print('H4 directed components',*[float(x) for x in (N4,pair,cyc,approx)])
single_error=F(32*246,S)
pair_error=F(6*496*300,S)
cycle_error=F(24*24*4*58*(4*4**3*294+116*(16+4+1)),256*S)
rad=single_error+pair_error+cycle_error
assert F(2254)<approx-rad<approx+rad<F(2257)
zlo=F(693147180559,10**12)
m2lo=F(2699161859,10**8); m2hi=F(2699161860,10**8)
lb=1+zlo*zlo*m2lo/2+sum(zlo**(2*k)*(approx-rad)**(k-1)/(m2hi**(k-2)*factorial(2*k)) for k in range(2,12))
print('H4 rigorous interval',float(approx-rad),float(approx+rad),'K lower',float(lb))
assert lb>F(918,10)
