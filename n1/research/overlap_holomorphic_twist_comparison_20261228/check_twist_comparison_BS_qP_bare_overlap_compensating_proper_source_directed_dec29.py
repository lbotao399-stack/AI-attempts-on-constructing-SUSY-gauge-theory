from mpmath import iv
from itertools import product
import sys,time
iv.dps=32
I=iv.mpc(0,1);Q=iv.mpf
Z=iv.matrix(2);Id=iv.eye(4)
sig=[iv.matrix([[0,1],[1,0]]),iv.matrix([[0,-I],[I,0]]),iv.matrix([[1,0],[0,-1]])]
def mat(a,b):
 r=iv.matrix(4)
 for i in range(2):
  for j in range(2):r[i,j+2]=a[i,j];r[i+2,j]=b[i,j]
 return r
G=[mat(-I*s,I*s) for s in sig]+[mat(iv.eye(2),iv.eye(2))]
n=[-I,Q(-1),Q(0),Q(0)];m=[0,0,I,Q(-1)];pn=[I/2,-Q(1)/2,0,0];pm=[0,0,-I/2,-Q(1)/2]
B=[-x/4 for x in n]
class J:
 def __init__(self,a):self.a=a
 @staticmethod
 def C(x):return J((x,0*x,0*x,0*x))
 @staticmethod
 def make(x):return x if isinstance(x,J) else J.C(x)
 def __add__(self,o):
  o=J.make(o);return J(tuple(a+b for a,b in zip(self.a,o.a)))
 __radd__=__add__
 def __neg__(self):return J(tuple(-a for a in self.a))
 def __sub__(self,o):return self+(-J.make(o))
 def __rsub__(self,o):return -self+o
 def __mul__(self,o):
  e,f,g,h=J.make(o).a;a,b,c,d=self.a
  return J((a*e,b*e+a*f,c*e+a*g,d*e+b*g+c*f+a*h))
 def __rmul__(self,o):return J.make(o)*self
 def ana(self,f,df,ddf):
  a,b,c,d=self.a
  return J((f(a),df(a)*b,df(a)*c,df(a)*d+ddf(a)*b*c))
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3)
 def __truediv__(self,o):return self*J.make(o).inv()
 def sin(self):return self.ana(iv.sin,iv.cos,lambda x:-iv.sin(x))
 def cos(self):return self.ana(iv.cos,lambda x:-iv.sin(x),lambda x:-iv.cos(x))
 def sqrt(self):return self.ana(iv.sqrt,lambda x:1/(2*iv.sqrt(x)),lambda x:-1/(4*x*iv.sqrt(x)))
 def at(self,i,j):return J(tuple(a[i,j] for a in self.a))
def add(xs):
 xs=list(xs);return sum(xs[1:],xs[0])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gamma(xs):return add([x*J.C(g) for x,g in zip(xs,G)])
def free(p,ext=False):
 s=[x.sin() for x in p];W=sum(1-x.cos() for x in p)-1
 om=(W*W+sum(x*x for x in s)).sqrt()
 V=(W*J.C(Id)+gamma(s)*I)/om
 if ext:
  R=J.C(Id)+gamma(s)*I/(om-W)
 else:
  R=J.C(Id)-gamma(s)*I/(om+W)
 return V,om,R
def fixture(N):
 h=iv.pi/N;q=[J((h,B[a],pm[a],Q(0))) for a in range(4)]
 VQ,oq,IQ=free(q,True);sums=[Q(0),Q(0)]
 for ix in product(range(N),repeat=4):
  if not any(ix):continue
  k=[2*h*(i if i<=N//2 else i-N) for i in ix]
  p=[q[a]+k[a] for a in range(4)]
  VP,op,DP=free(p)
  sk=[iv.sin(z) for z in k];hk=[2*iv.sin(z/2) for z in k];ck=[iv.cos(z/2) for z in k]
  sn=dot(sk,n);sm=dot(sk,m);K=sum(z*z for z in hk)
  vg=[-I*ck[nu]*(sn*m[nu]-sm*n[nu])/K for nu in range(4)]
  cN=-I*sn;cM=-I*sm;sN=dot([z.sin() for z in p],n)*I
  d0=J.C(Q(0));d1=J.C(Q(0))
  for nu in range(4):
   ang=q[nu]+k[nu]/2
   val=ang.cos()*J.C(G[nu])-ang.sin()*J.C(Id)*I
   valh=ang.cos()*J.C(G[nu])+ang.sin()*J.C(Id)*I
   D1=(val+VP*valh*VQ)/(2*(op+oq))
   zz=-(DP*D1*IQ)
   z2=zz.at(2,3);z3=zz.at(3,3)
   d0=d0+z2*(-vg[nu]*cN/6)
   d1=d1+(z2*(cN*cM)-z3*(cN*cN)+sN*z3*cN-sN*z2*cM)*(vg[nu]/6)
  sums[0]+=-I*d0.a[1];sums[1]+=-d1.a[3]
 return [z/N**4 for z in sums]
for N in map(int,sys.argv[1:] or ['4']):
 t=time.time();a=fixture(N);z=sum(a);print('interval',N,a,z,'seconds',time.time()-t,flush=True)
 if N==4:
  assert z.real.a>Q('-0.000083537014413349') and z.real.b<Q('-0.000083537014413348')
  assert z.imag.a>Q('-1e-30') and z.imag.b<Q('1e-30')
  print('PASS directed finite N4 bare overlap compensating-source Taylor moment',flush=True)
