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
 def ana(self,f,df,d2f,d3f):
  x=self.a[(0,0)];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(x));z=z+h*df(x)
  if LIM[0]+LIM[1]>=2:z=z+h*h*d2f(x)/2
  if LIM[0]+LIM[1]>=3:z=z+h*h*h*d3f(x)/6
  return z
 def sin(self):return self.ana(np.sin,np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x))
 def cos(self):return self.ana(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x),np.sin)
 def sqrt(self):return self.ana(np.sqrt,lambda x:1/(2*np.sqrt(x)),lambda x:-1/(4*x**1.5),lambda x:3/(8*x**2.5))
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4)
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
rows=defaultdict(F)
for co,X,Y,curv in PT:
 for hit in [0,1]:
  hard=[X,Y][hit];spec=[X,Y][1-hit]
  for f,target in enumerate(targets):
   for d,e in product(range(3),repeat=2):
    if len({d,e,f})!=3:continue
    sg=par([e,d,f] if hit==0 else [e,f,d])
    for mark in ['hard','spec','curv']:
     if mark!='spec' and spec!=target:continue
     if mark=='spec' and (not spec[1] or spec[0]!=target[0]):continue
     if mark=='hard' and not hard[1]:continue
     c=0
     for A,B,D,C in product(range(3),repeat=4):
      pc=eps(A,B,D) if hit==0 else eps(B,A,D)
      if mark=='hard':
       if B==f:c+=pc*eps(A,e,C)*eps(C,D,d)*sg
      elif mark=='spec':
       if C==D:c+=pc*eps(B,e,f)*eps(A,D,d)*sg
      else:
       if B==f:c+=pc*eps(D,e,C)*eps(A,C,d)*sg
     rows[mark,hard,spec,curv,d,e,f]+=co*c
rows={k:v for k,v in rows.items() if v}

def ddir(v):return n if v==N else m
def Dsym(p,v):return 1j*p.sin().fn(lambda a:a@ddir(v))
def con(p,l,v,b):
 return ((p+l/2).cos()).fn(lambda a:a@(ddir(v)*b))
def dprod(p,vs):
 z=J.C(1)
 for v in vs:z=z*Dsym(p,v)
 return z
def varyprod(p,l,vs,b):
 z=J.C(0)
 seqs=[vs] if len(vs)<2 or vs[0]==vs[1] else [vs,vs[::-1]]
 for vs in seqs:
  for j,v in enumerate(vs):z=z+dprod(p+l,vs[:j])*con(p,l,v,b)*dprod(p,vs[j+1:])
 return z/len(seqs)
def speccon(l,v,b,f):
 if f==0:return (l/2).cos().fn(lambda a:a@(ddir(v)*b))
 if f==1:return (l/2).sin().fn(lambda a:a@(1j*ddir(v)*b*pm))
 return (l/2).cos().fn(lambda a:a@(ddir(v)*b*pn*pn/2))
def evalpair(k,q0,d,e,f):
 global LIM
 dirs=[pm,pm,pn];slots=[3,3,2];LIM=(d,e)
 q=J({(0,0):q0,**({(1,0):dirs[d]} if d else {})});l=J({(0,0):np.zeros(4,complex),**({(0,1):dirs[e]} if e else {})})
 p=q+k;P,Q=data(p,'hard'),data(q,'ext');DP=P[-1];IQ=Q[-1].fn(lambda a:a[:,slots[d]])
 sn=np.sin(k)@n;sm=np.sin(k)@m;hk=2*np.sin(k/2);ck=np.cos(k/2);K=(hk*hk).sum(axis=1)
 vg=-1j*ck*(sn[:,None]*m-sm[:,None]*n)/K[:,None]
 out=sum(-(DP@D1mat(p,q,P,Q,a)@IQ)*J.C(vg[:,a,None]) for a in range(4))
 b=G[:,1,slots[e]]
 sums=[J.C(np.zeros(len(k),complex)) for _ in range(3)]
 for (mark,hard,spec,cv,D,E,F),w in rows.items():
  if (d,e,f)!=(D,E,F):continue
  resp=out.fn(lambda a:a[:,hard[0]])
  cur=J.C(-k)
  if mark=='hard':z=con(p,l,hard[1][0],b)*dprod(cur,cv);idx=0
  elif mark=='spec':z=speccon(l,spec[1][0],b,f)*dprod(cur,cv)*dprod(p,hard[1]);idx=1
  else:z=varyprod(cur,l,cv,b)*dprod(p,hard[1]);idx=2
  sums[idx]=sums[idx]+resp*z*float(w)
 return np.array([(-1j)**(d+e)*x.a.get((d,e),np.zeros(len(k),complex)) for x in sums])
def ev(N):
 q0=np.pi/N*np.ones(4);sm=np.zeros(3,complex);ii=np.arange(1,N**4)
 for off in range(0,len(ii),512):
  j=ii[off:off+512];ix=np.stack([(j//N**a)%N for a in range(4)],axis=1);k=2*np.pi*np.where(ix<=N//2,ix,ix-N)/N
  for d,e,f in itertools.permutations(range(3)):sm+=evalpair(k,q0,d,e,f).sum(axis=1)
 return sm/N**4
if __name__=='__main__':
 import itertools
 for side in map(int,sys.argv[1:]):
  x=ev(side);print('N',side,'P connector',x,'total',x.sum(),flush=True)
