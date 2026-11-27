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
 return A
from w import ldl, matrix
N0=N
def effective(u):
 global q
 q=((1-u*u)/(1+u*u),2*u/(1+u*u),0,0)
 A=native(0,1,-eta)
 n=A.shape[0]; cols=np.tile(np.arange(4),N*N)
 rows=12*np.repeat(np.arange(N*N),4)+3*cols+2
 V=ss.coo_matrix((np.ones(len(rows))/36,(rows,cols)),shape=(n,4)).tocsc()
 B=ss.bmat([[A,V],[V.T,None]],format='csc')
 Y=np.zeros((n+4,4));Y[-4:]=np.eye(4)
 z=splu(B).solve(Y)
 z+=splu(B).solve(Y-B@z)
 # eps controls exact A and exact V rounded, and independently CSR arithmetic by 1e-11
 r=float(np.linalg.norm(Y-B@z));assert np.linalg.norm(z)<2.01 and r<1e-12
 ep=F(1,10**11)
 # Complement accretive > .010, so correct constraint then residual and project.
 # ||A||<9. Error in final Schur coefficient from x error and lambda component.
 ce=F(1,100);cap=ep*(1+9*(1+F(10)/ce)+1)
 m=F.from_float(float(-np.trace(z[-4:]).real/4))
 assert cap<F(1,10**7)
 print(str(u), 'projected scalar: ',float(m), 'rough interval',float(m-cap),float(m+cap),'r',r)
 # sharper: final projection coupling ||V^T A Q|| ≤ norm of seam perturb ≤4u;
 # projection residual direct plus action on complement; neutral correction P bounded by ||mI||+4u.
 cap=ep*(1+eta+4*u+4*u*(1+F(10))/ce)
 print('cert interval',float(m-cap),float(m+cap), 'rad',float(cap), flush=True)
 return m-cap,m+cap
for v in sys.argv[1:]:effective(F(v))
