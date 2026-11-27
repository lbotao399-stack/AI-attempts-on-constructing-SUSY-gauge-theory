from fractions import Fraction as F
from itertools import product
N=36
one=(1,0,0,0);i=(0,1,0,0);k=(0,0,0,1)
def qmul(a,b):
 t,x,y,z=a;u,v,w,h=b
 return (t*u-x*v-y*w-z*h,t*v+x*u+y*h-z*w,t*w-x*h+y*u+z*v,t*h+x*w-y*v+z*u)
def inv(a):return a[0],-a[1],-a[2],-a[3]
powers=[one,k,qmul(k,k),inv(k)]
def link(x,j):
 t,x1,_,_=x;t%=N
 if j==0:return i if t==N-1 else one
 if j==1:return q if x1%N==N-1 else one
 if j==2:return powers[x1%4]
 if j==3:return k if t in (1,12) else one
 return one
def path(x,seq):
 x=list(x);p=one
 for d,z in seq:
  if z<0:x[d]-=1
  q=link(x,d);p=qmul(p,q if z>0 else inv(q))
  if z>0:x[d]+=1
 return p
def clov(x):
 out={}
 for a in range(4):
  for b in range(a+1,4):
   ps=(( (a,1),(b,1),(a,-1),(b,-1)),((b,1),(a,-1),(b,-1),(a,1)),((a,-1),(b,-1),(a,1),(b,1)),((b,-1),(a,1),(b,1),(a,-1)))
   q=[path(x,p) for p in ps];
   c=tuple(F(sum(t[j] for t in q),2) for j in (1,2,3))
   if any(c):out[a,b]=c
 return out
def gt(x,y):
 return x^y,(-1)**sum(bool(x&(1<<i))*bool(y&(1<<j)) for i in range(4) for j in range(i))
def trace(*ops):
 p,s=0,4
 for q in ops:
  p,k=gt(p,q);s*=k
 return s if p==0 else 0
import numpy as np,scipy.sparse as ss
from scipy.sparse.linalg import splu
import sys
eta=F(1,20155392)
pa=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
I4=np.eye(4); I3=np.eye(3)
G=[np.diag([1,1,-1,-1])]+[np.block([[np.zeros((2,2)),1j*p],[-1j*p,np.zeros((2,2))]]) for p in pa]
def Ad(a):
 w,x,y,z=a
 return np.array([[float(v) for v in row] for row in [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]])
def native(t,x,m):
 idx=lambda t,x:(t%N*N+x%N)
 I=[];J=[];V=[]
 def add(a,b,z):
  r,c=np.nonzero(z)
  I.extend(12*a+r);J.extend(12*b+c);V.extend(z[r,c])
 for tt,xx in product(range(N),repeat=2):
  a=idx(tt,xx); add(a,a,(4+float(m))*np.eye(12))
  for d in range(4):
   b=idx(tt+(d==0),xx+(d==1))
   h=Ad(link((tt,xx,0,0),d))*(-1 if (d==0 and tt==N-1) else 1)
   add(a,b,-np.kron((I4-G[d])/2,h))
   add(b,a,-np.kron((I4+G[d])/2,h.T))
 A=ss.coo_matrix((V,(I,J)),shape=(12*N*N,)*2).tocsc()
 B=np.zeros((12*N*N,12),complex);B[12*idx(t,x):12*(idx(t,x)+1)]=np.eye(12)
 F0=splu(A); X=F0.solve(B)
 for _ in range(2): X+=F0.solve(B-A@X)
 return X.reshape(N,N,12,12),np.linalg.norm(B-A@X),np.linalg.norm(X)
def markdeck(t,x,k):
 out=[]
 for (a,b),v in clov((t,x,0,0)).items():
  color=np.array(v,dtype=float)
  M=G[a]@G[b]
  if k==0 or (a==0)==(k==1):out.append(np.kron(M if k==0 else G[0]@M,color))
 return sum(out) if out else np.zeros((4,12))
def ports(X):
 B=markdeck(0,1,0)
 def ev(t,k,p):
  pol=G[0] if p else I4
  return -sum(np.trace(pol@markdeck(t,x,k)@X[t,x]@B.T).real for x in range(N))
 c=[ev(12,0,p) for p in (0,1)]
 t=[(ev(13,1,p)-ev(11,1,p))/2 for p in (1,0)]
 r=[(ev(13,2,p)-ev(11,2,p))/2 for p in (1,0)]
 return c+t+r+[t[0]*r[1]-t[1]*r[0],c[0]*t[1]-c[1]*t[0]]
def exact_res(X,u,m):
 from math import lcm,isqrt
 n=12*N*N; H=2**80
 Z=[[complex(z) for z in row] for row in X.reshape(n,12)]
 re=[[round(F(z.real)*H) for z in row] for row in Z]
 im=[[round(F(z.imag)*H) for z in row] for row in Z]
 dd=lcm(2*(u.denominator**2+u.numerator**2)**2,m.denominator)
 mat=[{} for _ in range(n)]
 def add(a,b,r,i=0):
  r*=dd;i*=dd
  assert F(r).denominator==F(i).denominator==1
  rr,ii=mat[a].get(b,(0,0))
  mat[a][b]=(rr+int(r),ii+int(i))
 sg=lambda t,d: -1 if t==N-1 and d==0 else 1
 coeff=lambda v: (int(v.real),int(v.imag))
 for t,x in product(range(N),repeat=2):
  a=12*(t*N+x)
  for j in range(12):add(a+j,a+j,4+m)
  for d in range(4):
   b=12*(((t+(d==0))%N)*N+(x+(d==1))%N)
   w,xx,y,z=map(F,link((t,x,0,0),d))
   ad=[[1-2*(y*y+z*z),2*(xx*y-w*z),2*(xx*z+w*y)],[2*(xx*y+w*z),1-2*(xx*xx+z*z),2*(y*z-w*xx)],[2*(xx*z-w*y),2*(y*z+w*xx),1-2*(xx*xx+y*y)]]
   for v,j in product(range(4),repeat=2):
    for c,k in product(range(3),repeat=2):
     f=-sg(t,d)*ad[c][k]/2
     if f:
      r,i=coeff((v==j)-G[d][v,j]); add(a+3*v+c,b+3*j+k,f*r,f*i)
      r,i=coeff((v==j)+G[d][v,j]); add(b+3*v+k,a+3*j+c,f*r,f*i)
 sq=0
 for a,row in enumerate(mat):
  rr=[0]*12;ii=[0]*12
  for b,(r,i) in row.items():
   if r or i:
    rb,ib=re[b],im[b]
    for k in range(12):
     rr[k]+=r*rb[k]-i*ib[k];ii[k]+=r*ib[k]+i*rb[k]
  if 12<=a<24:rr[a-12]-=H*dd
  sq+=sum(x*x+y*y for x,y in zip(rr,ii))
 return F(isqrt(sq)+1,H*dd)
def caps(t,k):
 # ||B||_2 <= sum of actual quaternion-clover color L1 coefficients; spin blocks unitary.
 return [sum(abs(c) for (a,b),v in clov((t,x,0,0)).items() if k==0 or (a==0)==(k==1) for c in v) for x in range(N)]
def bdport(t,k):
 from math import isqrt
 s=sum(x*x for x in caps(t,k))
 # sqrt of summed Frobenius^2 <= 2 sqrt(s).
 return 2*(isqrt(s.numerator//s.denominator)+1)*caps(0,0)[1]
def box(a,r):return a-r,a+r
def times(a,b):
 c=[x*y for x in a for y in b];return min(c),max(c)
def diff(a,b):return a[0]-b[1],a[1]-b[0]
for raw in sys.argv[1:]:
 u=F(raw);q=((1-u*u)/(1+u*u),2*u/(1+u*u),0,0)
 s=q[1]*q[1]
 gap=1/(4+F(N*N)/(2*s))-eta
 assert gap>0
 X,r,n=native(0,1,-eta); R=exact_res(X,u,-eta)
 # residual uses explicitly rounded grid; its port centers differ from float centers by far below 1e-6.
 delta=R/gap
 c=bdport(12,0); t=(bdport(11,1)+bdport(13,1))/2; z=(bdport(11,2)+bdport(13,2))/2
 bx=[box(F(float(y)),q*delta+F(1,10**6)) for y,q in zip(ports(X),(c,c,t,t,z,z))]
 c1,c2,t1,t2,r1,r2=bx
 P=diff(times(t1,r2),times(t2,r1)); D=diff(times(c1,t2),times(c2,t1))
 print('rational s',s,'gap',float(gap),'exact residual cap',float(R),'delta',float(delta),'port caps',c,t,z)
 print('certified m− P/D',tuple(map(float,P)),tuple(map(float,D)))
 assert D[0]>0
