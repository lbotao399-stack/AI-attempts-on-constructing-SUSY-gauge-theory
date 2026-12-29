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

import itertools
from collections import defaultdict
axes=[[int(i==j) for i in range(4)] for j in range(4)]
def eps(a,b,c):return 0 if len({a,b,c})<3 else (1 if (b-a)%3==1 else -1)
def path(mu,nu,base=None):
 x=[Q(0)]*4 if base is None else list(base);out=[]
 for a,sg in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  y=x.copy();y[a]+=Q(sg)/2;out.append((a,sg,y));x[a]+=sg
 return out
def clover(mu,nu):
 for a,b in [(0,0),(-1,0),(-1,-1),(0,-1)]:
  es=path(mu,nu,[a*x+b*y for x,y in zip(axes[mu],axes[nu])])
  for i,(ax,sg,x) in enumerate(es):
   y=x.copy();y[ax]-=Q(sg)/2
   if all(z==0 for z in y):yield es[i:]+es[:i];break
def records():
 fg=defaultdict(list);kg=defaultdict(list)
 for mu in range(4):
  for nu in range(mu+1,4):
   w=n[mu]*m[nu]-n[nu]*m[mu]
   if w!=0:
    for es in clover(mu,nu):
     for i,j in itertools.combinations(range(4),2):
      a,sa,x=es[i];b,sb,y=es[j]
      fg[a,b].append((w*sa*sb/4,[-v for v in x],[v-u for u,v in zip(x,y)]))
      fg[b,a].append((-w*sa*sb/4,[-v for v in y],[u-v for u,v in zip(x,y)]))
   es=path(mu,nu)
   for ijk in itertools.combinations(range(4),3):
    ee=[es[j] for j in ijk]
    for perm in itertools.permutations(range(3)):
     (a,sa,x),(b,sb,y),(c,sc,z)=[ee[perm.index(j)] for j in range(3)]
     kg[a,b,c].append((eps(*perm)*sa*sb*sc,[v-u for u,v in zip(x,y)],[v-u for u,v in zip(x,z)]))
 return fg,kg
FG,KG=records()
def row(rec,k,l):
 z=J.C(Q(0))
 for w,x,y in rec:
  phase=dot(l,y)+dot(k,x);z=z+(phase.cos()+phase.sin()*I)*w
 return z
def gauge(k,l):
 pg=[y+x for x,y in zip(k,l)];hp=[2*(x/2).sin() for x in pg];cp=[(x/2).cos() for x in pg]
 Kp=sum(x*x for x in hp);hk=[2*iv.sin(x/2) for x in k];ck=[iv.cos(x/2) for x in k]
 sk=[iv.sin(x) for x in k];sn=dot(sk,n);sm=dot(sk,m);K=sum(x*x for x in hk)
 G0=[-I*ck[a]*(sn*m[a]-sm*n[a])/K for a in range(4)];G1={}
 for a in range(4):
  for c in range(4):
   f=-row(FG[a,c],k,l)
   for b in range(4):
    if G0[b]==0:continue
    w=row(KG[a,b,c],k,l)
    if a==c:w=w+2*I*ck[a]*hk[b]
    if b==c:w=w+hp[a]*cp[b]*(2*I)
    f=f-w*G0[b]
   G1[a,c]=f/Kp/2
 return G1
def evalpair(k,q0,d,e):
 global LIM
 dirs=[pm,pm,pn];slots=[3,3,2];LIM=(d,e)
 q=[];l=[]
 for j in range(4):
  q.append(J({(0,0):q0[j],**({(1,0):dirs[d][j]} if d else {})}))
  l.append(J({(0,0):Q(0),**({(0,1):dirs[e][j]} if e else {})}))
 p=[q[j]+l[j]+k[j] for j in range(4)]
 P,Qd=data(p,'hard'),data(q,'ext')
 sk=[iv.sin(z) for z in k];sn=dot(sk,n);sm=dot(sk,m);cN=-I*sn;cM=-I*sm;sN=dot([z.sin() for z in p],n)*I
 Gmix=gauge(k,l);S=J.C(Q(0))
 for a in range(4):
  out=-(P[-1]*D1mat(p,q,P,Qd,a)*Qd[-1]);z2=out.at(2,slots[d]);z3=out.at(3,slots[d])
  z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
  for c in range(4):
   b=G[c][1,slots[e]]
   if b!=0:S=S+z*Gmix[a,c]*b
 return (-I)**(d+e)*S.a.get((d,e),Q(0))
def ev():
 N=4;q0=[iv.pi/4]*4;sm=Q(0)
 for a in range(4):
  for sign in [-1,1]:
   k=[Q(0)]*4;k[a]=sign*iv.pi/2
   for d,e in [(1,2),(2,1),(0,2),(2,0)]:sm+=evalpair(k,q0,d,e)
   print('mode',a,sign,'partial',sm/N**4,flush=True)
 return sm/N**4
a=ev();print('directed gauge mixed 8-axis',a,flush=True)
assert a.imag.a>Q('-1e-27') and a.imag.b<Q('1e-27')
print('PASS mixed gauge response actual bare axis')
