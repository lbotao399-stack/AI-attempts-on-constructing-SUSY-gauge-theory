from mpmath import iv
from itertools import product
import sys,time
iv.dps=30
I=iv.mpc(0,1);Q=iv.mpf
Id=iv.eye(4)
sig=[iv.matrix([[0,1],[1,0]]),iv.matrix([[0,-I],[I,0]]),iv.matrix([[1,0],[0,-1]])]
def mat(a,b):
 r=iv.matrix(4)
 for i in range(2):
  for j in range(2):r[i,j+2]=a[i,j];r[i+2,j]=b[i,j]
 return r
G=[mat(-I*s,I*s) for s in sig]+[mat(iv.eye(2),iv.eye(2))]
n=[-I,Q(-1),Q(0),Q(0)];m=[0,0,I,Q(-1)];pn=[I/2,-Q(1)/2,0,0];pm=[0,0,-I/2,-Q(1)/2]
LIM=(1,2)
class J:
 def __init__(self,a):self.a=a
 @staticmethod
 def C(x):return J({(0,0):x})
 @staticmethod
 def make(x):return x if isinstance(x,J) else J.C(x)
 def __add__(self,o):
  o=J.make(o);z=self.a.copy()
  for k,v in o.a.items():z[k]=z[k]+v if k in z else v
  return J(z)
 __radd__=__add__
 def __neg__(self):return J({k:-v for k,v in self.a.items()})
 def __sub__(self,o):return self+(-J.make(o))
 def __rsub__(self,o):return -self+o
 def __mul__(self,o):
  o=J.make(o);z={}
  for (i,j),a in self.a.items():
   for (k,l),b in o.a.items():
    d=(i+k,j+l)
    if d[0]>LIM[0] or d[1]>LIM[1]:continue
    v=a*b
    z[d]=z[d]+v if d in z else v
  return J(z)
 def __rmul__(self,o):return J.make(o)*self
 def ana(self,f,df,d2f,d3f):
  a=self.a[0,0];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(a))+h*df(a)
  if sum(LIM)>=2:z=z+h*h*d2f(a)/2
  if sum(LIM)>=3:z=z+h*h*h*d3f(a)/6
  return z
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4)
 def __truediv__(self,o):return self*(o.inv() if isinstance(o,J) else Q(1)/o)
 def sin(self):return self.ana(iv.sin,iv.cos,lambda x:-iv.sin(x),lambda x:-iv.cos(x))
 def cos(self):return self.ana(iv.cos,lambda x:-iv.sin(x),lambda x:-iv.cos(x),iv.sin)
 def sqrt(self):return self.ana(iv.sqrt,lambda x:1/(2*iv.sqrt(x)),lambda x:-1/(4*x*iv.sqrt(x)),lambda x:3/(8*x*x*iv.sqrt(x)))
 def at(self,i,j):return J({k:v[i,j] for k,v in self.a.items()})
def add(xs):
 xs=list(xs);return sum(xs[1:],xs[0])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gamma(xs):return add([x*J.C(g) for x,g in zip(xs,G)])
def data(p,mode='none'):
 s=[x.sin() for x in p];W=sum(1-x.cos() for x in p)-1
 o=(W*W+sum(x*x for x in s)).sqrt()
 A=W*J.C(Id)+gamma(s)*I;Ah=W*J.C(Id)-gamma(s)*I
 V=A/o
 if mode=='hard':U=J.C(Id)-gamma(s)*I/(o+W)
 elif mode=='ext':U=J.C(Id)+gamma(s)*I/(o-W)
 else:U=None
 return A,Ah,o,V,U
def f1(a,b):return -(a*b*(a+b)).inv()
def f2(a,b,c):return (a+b+c)/(a*b*c*(a+b)*(a+c)*(b+c))
def L(p,r,nu):
 z=(p[nu]+r[nu])/2
 return z.cos()*J.C(G[nu])-z.sin()*J.C(Id)*I, -z.cos()*J.C(G[nu])-z.sin()*J.C(Id)*I
def V2ordered(p,r,q,P,R,Qd,nu,mu):
 Ap,Aph,op,_,_=P;Ar,Arh,orr,_,_=R;Aq,Aqh,oq,_,_=Qd
 X,Xh=L(p,r,nu);Y,Yh=L(r,q,mu)
 Xk=Xh*Ar+Aph*X;Yk=Yh*Aq+Arh*Y
 if nu==mu:
  z=(p[nu]+q[nu])/2
  XY=(-z.cos()*J.C(Id)+z.sin()*J.C(G[nu])*I)/2
  XYh=(-z.cos()*J.C(Id)-z.sin()*J.C(G[nu])*I)/2
 else:XY=J.C(iv.matrix(4));XYh=XY
 XYk=XYh*Aq+Aph*XY+Xh*Y
 return (XY/oq+X*Yk*f1(orr,oq)+Ap*XYk*f1(op,oq)+Ap*Xk*Yk*f2(op,orr,oq))/2
def D1mat(p,r,P,R,nu):
 X,Xh=L(p,r,nu)
 return (X-P[3]*Xh*R[3])/(2*(P[2]+R[2]))
def evalpair(k,q0,d,e):
 global LIM
 degrees=[0,1,2];dirs=[pm,pm,pn];slots=[3,3,2];dd,ee=degrees[d],degrees[e];LIM=(dd,ee)
 q=[];l=[]
 for j in range(4):
  q.append(J({(0,0):q0[j],**({(1,0):dirs[d][j]} if dd else {})}))
  l.append(J({(0,0):Q(0),**({(0,1):dirs[e][j]} if ee else {})}))
 p=[q[j]+l[j]+k[j] for j in range(4)];r1=[q[j]+l[j] for j in range(4)];r2=[q[j]+k[j] for j in range(4)]
 P,R1,R2,Qd=data(p,'hard'),data(r1,'ext'),data(r2,'hard'),data(q,'ext')
 DP=P[-1];IQ=Qd[-1]
 sk=[iv.sin(z) for z in k];hk=[2*iv.sin(z/2) for z in k];ck=[iv.cos(z/2) for z in k]
 sn=dot(sk,n);sm=dot(sk,m);K=sum(z*z for z in hk)
 vg=[-I*ck[nu]*(sn*m[nu]-sm*n[nu])/K for nu in range(4)]
 cN=-I*sn;cM=-I*sm;sN=dot([z.sin() for z in p],n)*I
 sums=[[J.C(Q(0)),J.C(Q(0))] for _ in range(3)]
 for nu in range(4):
  if vg[nu]==0:continue
  for mu in range(4):
   b=G[mu][1,slots[e]]
   if b==0:continue
   other=[V2ordered(p,r1,q,P,R1,Qd,nu,mu),V2ordered(p,r2,q,P,R2,Qd,mu,nu)]
   for order,V in enumerate(other):
    irr=-(DP*V*IQ)
    if order==0:
     ext=-(DP*D1mat(p,r1,P,R1,nu)*R1[-1]*D1mat(r1,q,R1,Qd,mu)*IQ)
     seq=J.C(iv.matrix(4))
    else:
     seq=DP*D1mat(p,r2,P,R2,mu)*R2[-1]*D1mat(r2,q,R2,Qd,nu)*IQ
     ext=J.C(iv.matrix(4))
    for idx,out in enumerate([irr,seq,ext]):
     z2=out.at(2,slots[d]);z3=out.at(3,slots[d])
     sf=Q(1)/3 if order==0 else Q(1)/6
     if {d,e}=={1,2}:z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)*sf
     else:z=z2*cN*sf
     sums[idx][order]=sums[idx][order]+z*(vg[nu]*b)
 return [sum((-I)**(dd+ee)*a.a.get((dd,ee),Q(0)) for a in arr) for arr in sums]
def R1plain(p,q,nu):
 P,Qd=data(p,'hard'),data(q,'ext')
 return -(P[-1]*D1mat(p,q,P,Qd,nu)*Qd[-1]).a[(0,0)]
def ward():
 global LIM
 LIM=(0,0);q=[J.C(iv.pi/8) for _ in range(4)];k=[iv.pi/4,-iv.pi/2,Q(0),iv.pi/4];ell=[-iv.pi/2,iv.pi/4,iv.pi/2,Q(0)]
 l=[J.C(x) for x in ell];p=[q[j]+l[j]+k[j] for j in range(4)];r1=[q[j]+l[j] for j in range(4)];r2=[q[j]+k[j] for j in range(4)]
 P,R1,R2,Qd=data(p,'hard'),data(r1,'ext'),data(r2,'hard'),data(q,'ext')
 def XY(nu,mu):
  irr= -(P[-1]*V2ordered(p,r1,q,P,R1,Qd,nu,mu)*Qd[-1])
  ext= -(P[-1]*D1mat(p,r1,P,R1,nu)*R1[-1]*D1mat(r1,q,R1,Qd,mu)*Qd[-1])
  return (irr+ext).a[(0,0)]
 def YX(nu,mu):
  irr= -(P[-1]*V2ordered(p,r2,q,P,R2,Qd,mu,nu)*Qd[-1])
  seq= P[-1]*D1mat(p,r2,P,R2,mu)*R2[-1]*D1mat(r2,q,R2,Qd,nu)*Qd[-1]
  return (irr+seq).a[(0,0)]
 count=0
 for nu in range(4):
  xy=add([(-2*I*iv.sin(ell[mu]/2))*XY(nu,mu) for mu in range(4)])
  yx=add([(-2*I*iv.sin(ell[mu]/2))*YX(nu,mu) for mu in range(4)])
  ex=-R1plain(p,r1,nu)+iv.cos(ell[nu]/2)*R1plain(p,q,nu)
  ey=R1plain(r2,q,nu)-iv.cos(ell[nu]/2)*R1plain(p,q,nu)
  for z in [xy-ex,yx-ey]:
   for i in range(4):
    for j in range(4):
     v=z[i,j]
     assert v.real.a<=0<=v.real.b and v.imag.a<=0<=v.imag.b,(nu,i,j,v)
     assert v.real.a>Q('-1e-22') and v.real.b<Q('1e-22') and v.imag.a>Q('-1e-22') and v.imag.b<Q('1e-22')
     count+=1
 print('PASS full mixed centered R ordered moving-link second Ward',count,flush=True)
ward()
