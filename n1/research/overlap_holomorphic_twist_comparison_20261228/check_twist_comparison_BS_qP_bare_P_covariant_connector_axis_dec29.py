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

from itertools import permutations
def ddir(v):return n if v==N else m
def Dsym(p,v):return dot([x.sin() for x in p],ddir(v))*I
def plus(p,l):return [x+y for x,y in zip(p,l)]
def con(p,l,v,b):return sum((p[a]+l[a]/2).cos()*(ddir(v)[a]*b[a]) for a in range(4))
def dprod(p,vs):
 z=J.C(Q(1))
 for v in vs:z=z*Dsym(p,v)
 return z
def varyprod(p,l,vs,b):
 z=J.C(Q(0));seqs=[vs] if len(vs)<2 or vs[0]==vs[1] else [vs,vs[::-1]]
 for vs in seqs:
  for j,v in enumerate(vs):z=z+dprod(plus(p,l),vs[:j])*con(p,l,v,b)*dprod(p,vs[j+1:])
 return z/len(seqs)
def speccon(l,v,b,f):
 if f==0:return sum((l[a]/2).cos()*(ddir(v)[a]*b[a]) for a in range(4))
 if f==1:return sum((l[a]/2).sin()*(I*ddir(v)[a]*b[a]*pm[a]) for a in range(4))
 return sum((l[a]/2).cos()*(ddir(v)[a]*b[a]*pn[a]*pn[a]/2) for a in range(4))
def evalpair(k,q0,d,e,f):
 global LIM
 dirs=[pm,pm,pn];slots=[3,3,2];LIM=(d,e)
 q=[];l=[]
 for j in range(4):
  q.append(J({(0,0):q0[j],**({(1,0):dirs[d][j]} if d else {})}))
  l.append(J({(0,0):Q(0),**({(0,1):dirs[e][j]} if e else {})}))
 p=plus(q,k);P,Qd=data(p,'hard'),data(q,'ext')
 sk=[iv.sin(z) for z in k];sn=dot(sk,n);sm=dot(sk,m);hk=[2*iv.sin(z/2) for z in k];ck=[iv.cos(z/2) for z in k];K=sum(z*z for z in hk)
 vg=[-I*ck[a]*(sn*m[a]-sm*n[a])/K for a in range(4)]
 out=J.C(iv.matrix(4))
 for a in range(4):
  if vg[a]!=0:out=out-(P[-1]*D1mat(p,q,P,Qd,a)*Qd[-1])*vg[a]
 b=[G[a][1,slots[e]] for a in range(4)]
 sums=[J.C(Q(0)) for _ in range(3)]
 for (mark,hard,spec,cv,D,E,Ff),w in rows.items():
  if (d,e,f)!=(D,E,Ff):continue
  resp=out.at(hard[0],slots[d]);cur=[J.C(-x) for x in k]
  if mark=='hard':z=con(p,l,hard[1][0],b)*dprod(cur,cv);idx=0
  elif mark=='spec':z=speccon(l,spec[1][0],b,f)*dprod(cur,cv)*dprod(p,hard[1]);idx=1
  else:z=varyprod(cur,l,cv,b)*dprod(p,hard[1]);idx=2
  sums[idx]=sums[idx]+resp*z*(Q(w.numerator)/w.denominator)
 return [(-I)**(d+e)*x.a.get((d,e),Q(0)) for x in sums]
def ev():
 NN=4;q0=[iv.pi/NN]*4;sm=[Q(0)]*3
 for a in range(4):
  for sign in [-1,1]:
   k=[Q(0)]*4;k[a]=sign*iv.pi/2
   for d,e,f in permutations(range(3)):sm=[x+y for x,y in zip(sm,evalpair(k,q0,d,e,f))]
   print('mode',a,sign,'partial',[x/NN**4 for x in sm],flush=True)
 return [x/NN**4 for x in sm]
a=ev();print('directed three P connector arms',a,'total',sum(a),flush=True)
for z in a:assert z.imag.a>Q('-1e-27') and z.imag.b<Q('1e-27')
assert a[1].real.a<=0<=a[1].real.b
print('PASS exact directed P connectors axis')
