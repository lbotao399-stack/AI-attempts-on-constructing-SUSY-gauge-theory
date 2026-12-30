"""Conservative double-ball enclosure, using exact integer half-angle
trigonometric inputs and explicit machine-epsilon margins for each
finite matrix operation. See accompanying exact n=6 integer certificate."""
import numpy as np, math, sys,time
n=int(sys.argv[1]) if len(sys.argv)>1 else 32
assert n&(n-1)==0 and n>=4
shift=n//4;sg=[1,-1];S=1<<80
def ceildiv(a,b):return -((-a)//b)
def mid(lo,hi):
 c=(lo+hi)//2;return R(c,max(c-lo,hi-c))
class R:
 def __init__(self,c,e=0):self.c=int(c);self.e=int(e)
 @staticmethod
 def int(n):return R(n*S)
 def __neg__(self):return R(-self.c,self.e)
 def __add__(self,b):
  if isinstance(b,int):b=R.int(b)
  return R(self.c+b.c,self.e+b.e)
 def __sub__(self,b):return self+-b
 def __mul__(self,b):
  if isinstance(b,int):return R(self.c*b,self.e*abs(b))
  return R(self.c*b.c//S,ceildiv(abs(self.c)*b.e+abs(b.c)*self.e+self.e*b.e,S)+1)
 def __truediv__(self,b):
  assert isinstance(b,int) and b>0
  return R(self.c//b,ceildiv(self.e,b)+1)
 def sqrt(self):
  lo,hi=self.c-self.e,self.c+self.e
  assert lo>=0
  return mid(math.isqrt(lo*S),math.isqrt(hi*S)+1)
# cos(pi/2)=0, repeated half angles to pi/n
c=R.int(0);s=R.int(1);N=2
while N<n:
 cnew=((R.int(1)+c)/2).sqrt();s=((R.int(1)-c)/2).sqrt();c=cnew;N*=2
c2=c*c-s*s;s2=(s*c)*2
trc=[];trs=[];cp=c;sp=s
for j in range(n):
 trc.append(cp);trs.append(sp)
 cp,sp=cp*c2-sp*s2,sp*c2+cp*s2
# unit roundoff generous margin, used after every positive radius operation/group
EPS=2.0**-44
def up(x):
 # all radii nonnegative; grouped arithmetic uses at most a few dozen operations
 return np.nextafter((1+EPS)*np.asarray(x)+2.0**-1000,np.inf)
class B:
 def __init__(self,c,e=0):
  self.c=np.asarray(c,dtype=float);self.e=np.asarray(e,dtype=float)
 def __neg__(self):return B(-self.c,self.e)
 def __add__(self,b):
  if not isinstance(b,B):b=B(b)
  return B(self.c+b.c,up(self.e+b.e+EPS*(np.abs(self.c)+np.abs(b.c))))
 __radd__=__add__
 def __sub__(self,b):return self+-b if isinstance(b,B) else self+B(-b)
 def __rsub__(self,b):return -self+b
 def __mul__(self,b):
  if not isinstance(b,B):b=B(b)
  return B(self.c*b.c,up(np.abs(self.c)*b.e+np.abs(b.c)*self.e+self.e*b.e+EPS*np.abs(self.c)*np.abs(b.c)))
 __rmul__=__mul__
 def inv(self):
  v=np.abs(self.c);low=(1-EPS)*(v-self.e)
  assert np.all(low>0), np.min(low)
  return B(1/self.c,up(self.e/(v*low)+EPS/v))
 def __truediv__(self,b):
  if not isinstance(b,B):b=B(b)
  return self*b.inv()
 def sqrt(self):
  low=(1-EPS)*(self.c-self.e);assert np.all(low>0)
  return B(np.sqrt(self.c),up(self.e/np.sqrt(low)+EPS*np.sqrt(self.c)))
 def take(self,ix):return B(self.c[ix],self.e[ix])
def trig(xs):
 return B([r.c/S for r in xs],up([r.e/S+EPS*abs(r.c/S) for r in xs]))
co=trig(trc);si=trig(trs)
def l1(z):return up(np.abs(z.real)+np.abs(z.imag))
def mx(z):return np.max(l1(z),axis=(-1,-2))
class M:
 def __init__(self,c,e=0):self.c=np.asarray(c,dtype=complex);self.e=np.asarray(e,dtype=float)
 def __neg__(self):return M(-self.c,self.e)
 def __add__(self,b):return M(self.c+b.c,up(self.e+b.e+EPS*(mx(self.c)+mx(b.c))))
 def __sub__(self,b):return self+-b
 def __matmul__(self,b):
  a=self.c;c=b.c;z=a@c;ma=mx(a);mb=mx(c)
  return M(z,up(4*(ma*b.e+mb*self.e+self.e*b.e)+64*EPS*ma*mb))
 def sc(self,b):
  if not isinstance(b,B):b=B(b)
  return M(self.c*b.c[...,None,None],up(mx(self.c)*b.e+np.abs(b.c)*self.e+self.e*b.e+EPS*mx(self.c)*np.abs(b.c)))
 def timesi(self):return M(1j*self.c,self.e)
 def tr(self):
  z=np.trace(self.c,axis1=-2,axis2=-1)
  return z,up(4*self.e+16*EPS*mx(self.c))
s1=np.array([[0,1],[1,0]],complex);s2=np.array([[0,-1j],[1j,0]],complex);s3=np.diag([1,-1]);I2=np.eye(2)
g=[M(np.kron(s1,s1)),M(np.kron(s1,s2)),M(np.kron(s1,s3)),M(np.kron(s2,I2))]
C=g[0]@g[1]@g[2]@g[3];I=M(np.eye(4));F=g[3]@C
p2,p3,p4=np.meshgrid(np.arange(n),np.arange(n),np.arange(n),indexing='ij');p2=p2.ravel();p3=p3.ravel();p4=p4.ravel()
def flat(idx):
 k=B(-1);ss=B(0);sl=M(np.zeros((4,4)))
 for i,j in enumerate(idx):
  c=co.take(j);s=si.take(j);k=k+1-c;ss=ss+s*s;sl=sl+g[i].sc(s)
 X=I.sc(k)+sl.timesi();w=(k*k+ss).sqrt();W=(C@X).sc(w.inv());P=[(I+W.sc(a)).sc(.5) for a in sg];K=I-sl.timesi().sc((w+k).inv())
 return w,P,K
res=0j;er=0.;tm=time.time()
for j in range(n):
 p1=np.ones_like(p2)*j;vp=[p1,p2,p3,p4];w,P,K=flat(vp)
 B1=C@(I.sc(si.take(p1))+g[0].sc(co.take(p1)).timesi());B2=C@(I.sc(si.take(p2))+g[1].sc(co.take(p2)).timesi())
 Bd={1:(B1-B2.timesi()).sc(.5),-1:(B1+B2.timesi()).sc(.5)}
 Bdd=(C@(I.sc(co.take(p1)+co.take(p2))-(g[0].sc(si.take(p1))+g[1].sc(si.take(p2))).timesi())).sc(.5)
 d2=(P[0]@Bdd@P[1]+P[1]@Bdd@P[0]).sc(w.inv());term=M(np.zeros((4,4)))
 for l in sg:
  vq=vp.copy();vq[2]=(p3-l*shift)%n;v,Q,L=flat(vq);B1=Bd[l];Bc=Bd[-l]
  d=(P[0]@B1@Q[1]+P[1]@B1@Q[0]).sc(2/(w+v) if False else (w+v).inv()*2);dc=(Q[0]@Bc@P[1]+Q[1]@Bc@P[0]).sc((w+v).inv()*2);d=(C@d).sc(.5);dc=(C@dc).sc(.5)
  term=term+(K@d@L@dc@K).sc(2)
  for i,s in enumerate(sg):
   for h,t in enumerate(sg):
    for r,u in enumerate(sg):
     sm=s+t+u
     if abs(sm)==3:continue
     den=(w+v)*(w+v) if s==u else w*(w+v)*2
     d2=d2+(P[i]@B1@Q[h]@Bc@P[r]).sc(den.inv()*(-4*sm))
 d2=(C@d2).sc(.5)
 tr,err=(F@(term-K@d2@K)).tr()
 z=tr.sum()
 # conservative linear summation rounding, independent of actual pairwise algorithm
 err_sum=up(err.sum()*(1+EPS*len(err))+EPS*len(err)*l1(tr).sum())
 er=float(up(er+err_sum+EPS*(abs(res)+abs(z))*2));res+=z
 if (j+1)%8==0:print('slice',j+1,'partial',res/n**4,'bound',er/n**4,flush=True)
res/=n**4;er=float(up(er/n**4+EPS*(abs(res.real)+abs(res.imag))))
print('n',n,'center',res,'conservative ball radius',er,'seconds',time.time()-tm)
assert res.real-er>0
