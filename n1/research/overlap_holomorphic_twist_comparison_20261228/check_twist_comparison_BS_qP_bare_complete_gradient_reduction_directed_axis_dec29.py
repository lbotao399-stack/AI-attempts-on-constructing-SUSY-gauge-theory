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
 def ana(self,f,df,d2f,d3f,d4f):
  a=self.a[0,0];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(a))+h*df(a)
  if sum(LIM)>=2:z=z+h*h*d2f(a)/2
  if sum(LIM)>=3:z=z+h*h*h*d3f(a)/6
  if sum(LIM)>=4:z=z+h*h*h*h*d4f(a)/24
  return z
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4,lambda x:24/x**5)
 def __truediv__(self,o):return self*(o.inv() if isinstance(o,J) else Q(1)/o)
 def sin(self):return self.ana(iv.sin,iv.cos,lambda x:-iv.sin(x),lambda x:-iv.cos(x),iv.sin)
 def cos(self):return self.ana(iv.cos,lambda x:-iv.sin(x),lambda x:-iv.cos(x),iv.sin,iv.cos)
 def sqrt(self):return self.ana(iv.sqrt,lambda x:1/(2*iv.sqrt(x)),lambda x:-1/(4*x*iv.sqrt(x)),lambda x:3/(8*x*x*iv.sqrt(x)),lambda x:-15/(16*x*x*x*iv.sqrt(x)))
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
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

from itertools import permutations
def plus(k,q):return [x+y for x,y in zip(k,q)]
def neg(k):return [-x for x in k]
def ddir(v):return n if v==N else m
def dprod(p,vs):
 z=J.C(Q(1))
 for v in vs:z=z*dot([x.sin() for x in p],ddir(v))*I
 return z
def spinGauge(k,q):
 p=plus(q,k);P,Qd=data(p,'hard'),data(q,'ext')
 h=[2*(x/2).sin() for x in k];ck=[(x/2).cos() for x in k];s=[x.sin() for x in k];K=sum(x*x for x in h);sn=dot(s,n);sm=dot(s,m)
 z=J.C(iv.matrix(4))
 for a in range(4):
  vg=ck[a]*(sn*m[a]-sm*n[a])*(-I)/K
  z=z-(P[-1]*D1mat(p,q,P,Qd,a)*Qd[-1])*vg
 return z
def spec(vs,l,f):
 if not vs:return J.C(Q(1 if f==0 else 0))
 w=ddir(vs[0])
 if f==0:return dot([x.sin() for x in l],w)*I
 if f==1:return dot([x.cos() for x in l],[a*b for a,b in zip(w,pm)])
 return dot([x.sin() for x in l],[a*b*b for a,b in zip(w,pn)])*I/2
def evalpair(k,q0,d,e,f,dir,deg):
 global LIM
 dirs=[pm,pm,pn];slots=[3,3,2];LIM=(d,deg)
 q=[];l=[]
 for j in range(4):
  q.append(J({(0,0):q0[j],**({(1,0):dirs[d][j]} if d else {})}))
  l.append(J({(0,0):Q(0),(0,1):dir[j]}))
 kk=[J.C(z) for z in k];p0=plus(q,kk);p=plus(p0,l)
 A0=spinGauge(kk,q);AQ=spinGauge(kk,plus(q,l));AK=spinGauge(plus(kk,l),q)
 S=J.C(Q(0));T=J.C(Q(0))
 for co,X,Y,cv in PT:
  c1=-2*Q(co.numerator)/co.denominator;c2=-Q(co.numerator)/co.denominator
  for hit in [0,1]:
   hard=[X,Y][hit];spect=[X,Y][1-hit]
   if spect[0]!=targets[f][0]:continue
   a0=A0.at(hard[0],slots[d]);aq=AQ.at(hard[0],slots[d]);ak=AK.at(hard[0],slots[d])
   H0=dprod(p0,hard[1]);H1=dprod(p,hard[1]);C0=dprod(neg(kk),cv);C1=dprod(plus(neg(kk),l),cv);F0=J.C(Q(1 if spect==targets[f] else 0));F1=spec(spect[1],l,f)
   S=S+(a0*H0*C0*F1-aq*H1*C0*F0)*c1
   T=T+(ak*H1*C0-a0*H0*C1)*F0*c2
 return [z.a.get((d,deg),Q(0)) for z in [S,T]]
def evaluate(k,q0,d,e,f):
 dir=[pm,pm,pn][e]
 sm=[-2*I*z for z in evalpair(k,q0,d,e,f,dir,e+1)]
 if e==2:sm=[x-I/12*y for x,y in zip(sm,evalpair(k,q0,d,e,f,[a**3 for a in dir],1))]
 return [(-I)**(d+e)*x for x in sm]
def ev():
 NN=4;q0=[iv.pi/NN]*4;sm=[Q(0)]*2
 for a in range(4):
  for sign in [-1,1]:
   k=[Q(0)]*4;k[a]=sign*iv.pi/2
   for d,e,f in permutations(range(3)):sm=[x+y for x,y in zip(sm,evaluate(k,q0,d,e,f))]
   print('mode',a,sign,'partial',[x/NN**4 for x in sm],flush=True)
 return [x/NN**4 for x in sm]
a=ev();z=sum(a);print('directed lower source and translation',a,'total',z,flush=True)
assert z.real.a>Q('0.0002036203285382244620125260') and z.real.b<Q('0.0002036203285382244620125263')
assert z.imag.a>Q('-1e-27') and z.imag.b<Q('1e-27')
print('PASS exact independent combined source Ward reduction')
