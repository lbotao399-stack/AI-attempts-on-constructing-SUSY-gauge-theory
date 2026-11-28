from pathlib import Path
from math import factorial
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import itertools,json,sys,runpy,contextlib,io
import numpy as np
from scipy.linalg import qr
import check
E=[]
for m in range(5):
 for i,j,k,l in itertools.product(range(6),range(6),range(5),range(5)):
  if i+j+m<=5 and k+l+m<=4 and (i+j+m)%2==1 and (k+l+m)%2==0 and (j+l+m)%2==0:E.append((i,j,k,l,m))
assert len(E)==98
EPS=tuple(E)
DEN=16
def candidate():
 # Finite interpolation design, not samples from any law.
 rng=np.random.default_rng(142857)
 a=np.unique(rng.integers(-10,11,size=(3000,5)),axis=0)
 X,A,Y,B,D=a.T
 ok=(DEN*DEN-X*X-A*A)*(DEN*DEN-Y*Y-B*B)>(DEN*D)**2
 return a[ok]
def basis(x):
 return np.array([np.prod(np.array(x/DEN)**np.array(e)) for e in EPS])
def mods(x):
 p=2147483647
 X=[[pow(v*pow(DEN,-1,p)%p,z,p) for v,z in zip(map(int,xx),e)] for xx in x for e in EPS]
 return np.array([int(np.prod(np.array(z,dtype=object)))%p for z in X],dtype=object).reshape(len(x),len(EPS))
def modrank(M):
 p=2147483647;T=M.copy();n=0
 for j in range(T.shape[1]):
  b=next((b for b in range(n,len(T)) if T[b,j]),None)
  if b is None:continue
  T[[b,n]]=T[[n,b]];T[n]=T[n]*pow(int(T[n,j]),-1,p)%p
  T[n+1:]=(T[n+1:]-T[n+1:,j,None]*T[n])%p;n+=1
 return n
def fit_data(phys):
 A=candidate(); G=np.array([basis(x) for x in A]); norm=np.sqrt((G*G).sum(axis=0))
 _,_,ix=qr((G/norm).T,pivoting=True,mode='economic')
 assert modrank(mods(A[ix[:98]]))==98
 return A[ix[:98]],A[ix[98:118]]
def points(A):
 x,a,y,b,d=(A/DEN).T
 C=np.sqrt((1-x*x-a*a)*(1-y*y-b*b)-d*d)
 u=np.sqrt(1-x*x-a*a)
 q=np.array([x,a,u,0*x]).T
 s=[np.array([y,b,sign*C/u,d/u]).T for sign in [1,-1]]
 return q,s
from check import I,tilt,iv,cheb,comb
@lru_cache(None)
def mtilt(t,i,j):
 z=sum((tilt(t,i+2*k)*I((-1)**k*comb(j,k)) for k in range(j+1)),I(0))
 return z.div(tilt(t,0))
@lru_cache(None)
def scalar(t,i,j,h):
 if j%2:return I(0)
 p=j//2
 return I(sum(F((-1)**v*comb(h,v),2*p+2*v+1) for v in range(h+1)))*mtilt(t,i,p+h)
def exact_weights(N=20):
 K=[I(0) for _ in range(N+1)]
 for n in range(0,N+1,2):
  for j in range(n//2+1):
   K[n-2*j]=K[n-2*j]+iv(n+1)*I(F((n+1)*cheb(n,j),4))
 J=[]
 for i,j,k,l,m in E:
  r=I(0)
  for n in range(0,N+1,2):
   for u in range(n+1):
    for v in range(n-u+1):
     w=n-u-v
     if (m+w)%2 or (j+v)%2 or (l+u)%2:continue
     h=(m+w)//2
     cf=(-1)**(u+w)*comb(n,u)*comb(n-u,v)*F(comb(2*h,h),4**h)
     r=r+I(cf)*K[n]*scalar(24,i+u,j+v,h)*scalar(40,k+v,l+u,h)
  J.append(r)
 return J
def bootstrap(base):
 src=Path(base).read_text()
 assert sha256(src.encode()).hexdigest()==Path('middle-numeric.pinned.sha256').read_text().strip()
 stop=src.index('a0=time.monotonic();')
 a={}
 exec(compile(src[:stop],base,'exec'),a)
 return a
if __name__=='__main__':
 a=bootstrap('middle-numeric.py');nodes,holds=fit_data(a)
 from math import sqrt
 phi=(1+sqrt(5))/2
 dirs=np.array([np.roll([0,u,v*phi],j) for j in range(3) for u in [-1,1] for v in [-1,1]])/sqrt(1+phi*phi)
 z,W=a['g']['tilted'](32,3)
 rs=np.array([np.r_[t,np.sqrt(1-t*t)*v] for t in z for v in dirs]);ww=np.repeat(W/12,12)
 def p(A):
  q,ss=points(A)
  w=np.array([0,1,0,0])
  vv=[]
  for s in ss:
   # Raw polynomial only; divide by exact-target shared kernel in float diagnostic.
   y=[]
   for j in range(len(q)):
    qq=np.repeat(q[j:j+1],36,axis=0);sr=np.repeat(s[j:j+1],36,axis=0)
    raw=a['obs'](qq,sr,rs,w)[1];k=qq[0]@a['mul'](w,sr[0])
    y.append(float(ww@raw/np.exp(8*k)))
   vv.append(y)
  return np.mean(vv,axis=0)
 W=exact_weights()
 G=np.array([basis(x) for x in nodes]);v=p(nodes);cc=np.linalg.solve(G,v)
 rr=np.einsum('ij,j->i',np.array([basis(x) for x in holds]),cc,optimize=False)-p(holds)
 jf=np.array([float((x.l+x.h)/2) for x in W])
 exactW=[[str(x.l),str(x.h)] for x in W]
 x=dict(status='EXACT_NODE_RANK_AND_MOMENTS_FLOAT_MARK_VALUES_NO_SIGN_CERT',
     nodes_int=nodes.tolist(),common_denominator=DEN,exponents=E,exact_functional_weights=exactW,mark_values_float=v.tolist(),
     rank_mod_2147483647=98,interp_condition=float(np.linalg.cond(G)),held_out_max_abs=float(np.max(np.abs(rr))),
     raw_middle_approx=float(np.sum(jf*cc)),coefficient_L1_2m_float=float(sum(abs(z)*2**e[-1] for z,e in zip(cc,E))),
     max_moment_width=float(max(x.h-x.l for x in W)))
 print(json.dumps(x))
