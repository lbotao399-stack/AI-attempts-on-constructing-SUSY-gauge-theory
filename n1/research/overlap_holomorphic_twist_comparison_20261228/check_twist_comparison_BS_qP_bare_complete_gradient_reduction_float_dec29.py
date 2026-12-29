import numpy as np,sys
I=1j
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
Z=np.zeros((2,2),complex);Id2=np.eye(2,dtype=complex)
G=np.array([np.block([[Z,-1j*a],[1j*a,Z]]) for a in sig]+[np.block([[Z,Id2],[Id2,Z]])])
Id=np.eye(4,dtype=complex)
n=np.array([-1j,-1,0,0]);m=np.array([0,0,1j,-1]);pn=np.array([1j/2,-1/2,0,0]);pm=np.array([0,0,-1j/2,-1/2])
def gam(x):return np.einsum('...i,ijk->...jk',x,G)
LIM=(1,2)
def indices():
 return [(i,j) for i in range(LIM[0]+1) for j in range(LIM[1]+1)]
class J:
 __array_priority__=10000
 def __init__(self,a):self.a=a
 @staticmethod
 def C(x):
  x=np.asarray(x,dtype=complex)
  return J({(0,0):x})
 @staticmethod
 def make(x):return x if isinstance(x,J) else J.C(x)
 def __add__(self,o):
  o=J.make(o); z=self.a.copy()
  for k,v in o.a.items():z[k]=z[k]+v if k in z else v
  return J(z)
 __radd__=__add__
 def __neg__(self):return J({k:-v for k,v in self.a.items()})
 def __sub__(self,o):return self+(-J.make(o))
 def __rsub__(self,o):return -self+o
 def op(self,o,m):
  o=J.make(o);z={}
  for (i,j),a in self.a.items():
   for (k,l),b in o.a.items():
    d=(i+k,j+l)
    if d[0]>LIM[0] or d[1]>LIM[1]:continue
    v=a@b if m else a*b
    z[d]=z[d]+v if d in z else v
  return J(z)
 def __mul__(self,o):return self.op(o,False)
 def __rmul__(self,o):return J.make(o).op(self,False)
 def __matmul__(self,o):return self.op(o,True)
 def ana(self,f,df,d2f,d3f,d4f):
  x=self.a[(0,0)];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(x));z=z+h*df(x)
  if LIM[0]+LIM[1]>=2:z=z+h*h*d2f(x)/2
  if LIM[0]+LIM[1]>=3:z=z+h*h*h*d3f(x)/6
  if LIM[0]+LIM[1]>=4:z=z+h*h*h*h*d4f(x)/24
  return z
 def sin(self):return self.ana(np.sin,np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x),np.sin)
 def cos(self):return self.ana(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x),np.sin,np.cos)
 def sqrt(self):return self.ana(np.sqrt,lambda x:1/(2*np.sqrt(x)),lambda x:-1/(4*x**1.5),lambda x:3/(8*x**2.5),lambda x:-15/(16*x**3.5))
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4,lambda x:24/x**5)
 def __truediv__(self,o):
  return self*(o.inv() if isinstance(o,J) else 1/o)
 def fn(self,f):return J({k:f(v) for k,v in self.a.items()})
def scal(s):return s.fn(lambda v:v[...,None,None])
def gJ(s):return s.fn(gam)
def data(p,mode='none'):
 s=p.sin();W=(1-p.cos()).fn(lambda v:v.sum(axis=-1))-1; ss=(s*s).fn(lambda v:v.sum(axis=-1));o=(W*W+ss).sqrt()
 A=scal(W)*Id+1j*gJ(s);Ah=scal(W)*Id-1j*gJ(s);V=A/scal(o)
 if mode=='hard':
  den=o+W;alt=ss/(o-W);mask=np.real(W.a[(0,0)])<0
  den=J({k:np.where(mask,alt.a.get(k,0),den.a.get(k,0)) for k in set(alt.a)|set(den.a)})
  U=Id-1j*gJ(s)/scal(den)
 elif mode=='ext':U=Id+1j*gJ(s)/scal(o-W)
 else:U=None
 return A,Ah,o,V,U
def f1(a,b):return -(a*b*(a+b)).inv()
def f2(a,b,c):return (a+b+c)/(a*b*c*(a+b)*(a+c)*(b+c))
def L(p,r,nu):
 z=(p+r).fn(lambda a:a[...,nu])/2
 return scal(z.cos())*G[nu]-1j*scal(z.sin())*Id, -scal(z.cos())*G[nu]-1j*scal(z.sin())*Id
def V2ordered(p,r,q,P,R,Q,nu,mu):
 Ap,Aph,op,_,_=P;Ar,Arh,orr,_,_=R;Aq,Aqh,oq,_,_=Q
 X,Xh=L(p,r,nu);Y,Yh=L(r,q,mu)
 Xk=Xh@Ar+Aph@X;Yk=Yh@Aq+Arh@Y
 if nu==mu:
  z=(p+q).fn(lambda a:a[...,nu])/2
  XY=(-scal(z.cos())*Id+1j*scal(z.sin())*G[nu])/2
  XYh=(-scal(z.cos())*Id-1j*scal(z.sin())*G[nu])/2
 else:XY=J.C(np.zeros((4,4),complex));XYh=XY
 XYk=XYh@Aq+Aph@XY+Xh@Y
 V2=XY/scal(oq)+(X@Yk)*scal(f1(orr,oq))+(Ap@XYk)*scal(f1(op,oq))+(Ap@Xk@Yk)*scal(f2(op,orr,oq))
 return V2/2
def D1mat(p,r,P,R,nu):
 X,Xh=L(p,r,nu)
 return (X-P[3]@Xh@R[3])/(2*scal(P[2]+R[2]))
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

def ddir(v):return n if v==N else m
def dprod(p,vs):
 z=J.C(1)
 for v in vs:z=z*(1j*p.sin().fn(lambda a:a@ddir(v)))
 return z
def spinGauge(k,q,d):
 p=q+k;P,Q=data(p,'hard'),data(q,'ext');DP=P[-1];IQ=Q[-1].fn(lambda a:a[:,[3,3,2][d]])
 h=(k/2).sin()*2;ck=(k/2).cos();s=k.sin();K=(h*h).fn(lambda a:a.sum(axis=-1));sn=s.fn(lambda a:a@n);sm=s.fn(lambda a:a@m)
 z=J.C(0)
 for a in range(4):
  vg=-1j*ck.fn(lambda v:v[...,a])*(sn*m[a]-sm*n[a])/K
  z=z-(DP@D1mat(p,q,P,Q,a)@IQ)*vg.fn(lambda v:v[...,None])
 return z
def spec(vs,l,f):
 if not vs:return J.C(1 if f==0 else 0)
 w=ddir(vs[0])
 if f==0:return 1j*l.sin().fn(lambda a:a@w)
 if f==1:return l.cos().fn(lambda a:a@(w*pm))
 return 1j*l.sin().fn(lambda a:a@(w*pn*pn/2))
def evalpair(k,q0,d,e,f,dir,deg):
 global LIM
 dirs=[pm,pm,pn];LIM=(d,deg)
 q=J({(0,0):q0,**({(1,0):dirs[d]} if d else {})});l=J({(0,0):np.zeros(4,complex),(0,1):dir})
 kk=J.C(k);p0=q+kk;p=p0+l
 A0=spinGauge(kk,q,d);AQ=spinGauge(kk,q+l,d);AK=spinGauge(kk+l,q,d)
 S=J.C(np.zeros(len(k),complex));T=J.C(np.zeros(len(k),complex))
 for co,X,Y,cv in PT:
  c1=-2*float(co);c2=-float(co)
  for hit in [0,1]:
   hard=[X,Y][hit];spect=[X,Y][1-hit]
   if spect[0]!=targets[f][0]:continue
   a0=A0.fn(lambda a:a[:,hard[0]]);aq=AQ.fn(lambda a:a[:,hard[0]]);ak=AK.fn(lambda a:a[:,hard[0]])
   H0=dprod(p0,hard[1]);H1=dprod(p,hard[1]);C0=dprod(-kk,cv);C1=dprod(-kk+l,cv);F0=J.C(1 if spect==targets[f] else 0);F1=spec(spect[1],l,f)
   S=S+c1*(a0*H0*C0*F1-aq*H1*C0*F0)
   T=T+c2*(ak*H1*C0-a0*H0*C1)*F0
 return np.array([z.a.get((d,deg),np.zeros(len(k),complex)) for z in [S,T]])
def evaluate(k,q0,d,e,f):
 dir=[pm,pm,pn][e]
 sm=-2j*evalpair(k,q0,d,e,f,dir,e+1)
 # actual b=−2dir; pure gradient differs by +v²dir³/12, correct original by -dir³/12
 if e==2:sm+=(-1j/12)*evalpair(k,q0,d,e,f,dir**3,1)
 return (-1j)**(d+e)*sm
def ev(NN,axis=False):
 q0=np.pi/NN*np.ones(4);sm=np.zeros(2,complex)
 if axis:ks=np.concatenate([np.eye(4)*np.pi/2,-np.eye(4)*np.pi/2])
 else:
  ii=np.arange(1,NN**4);ix=np.stack([(ii//NN**a)%NN for a in range(4)],axis=1);ks=2*np.pi*np.where(ix<=NN//2,ix,ix-NN)/NN
 for off in range(0,len(ks),256):
  k=ks[off:off+256]
  for d,e,f in itertools.permutations(range(3)):sm+=evaluate(k,q0,d,e,f).sum(axis=1)
 return sm/NN**4
if __name__=='__main__':
 import itertools
 x=ev(4,True);print('axis Ward lower + translation',x,'total',x.sum(),flush=True)
 for side in map(int,sys.argv[1:]):
  x=ev(side);print('N',side,'lower + translation',x,'total',x.sum(),flush=True)
