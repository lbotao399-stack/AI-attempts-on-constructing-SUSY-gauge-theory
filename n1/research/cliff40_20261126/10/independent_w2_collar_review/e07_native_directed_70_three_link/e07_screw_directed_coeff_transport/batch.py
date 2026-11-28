import argparse, contextlib, io, json, runpy,sys,time
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import numpy as np
from mpmath import iv, mp
from check import pts, haar
arg=argparse.ArgumentParser();arg.add_argument('base',type=Path);arg.add_argument('legacy');arg.add_argument('--index',type=int,default=5);arg.add_argument('--batch',nargs=2,type=int);a=arg.parse_args()
assert sha256(a.base.read_bytes()).hexdigest()=='c129963c5b9c737ee5c83c7c5b28647f9a0438cc83bd84d65c5e4337e36f09cd'
sys.argv=[str(a.base),a.legacy]
with contextlib.redirect_stdout(io.StringIO()): env=runpy.run_path(a.base)
t=time.monotonic()
iv.dps=38; mp.dps=60
I,C=iv.mpf,iv.mpc
def F(x):
 x=Fraction(x);return I(x.numerator)/x.denominator
def z(x):return C(float(x.real),float(x.imag))
def bnds(x):return [str(mp.mpf(q._mpi_[0])) for q in [x.a,x.b]]
def exact(x):
 s,a,e,_=x._mpi_[0]
 return Fraction((-1)**s*a)*Fraction(2)**e
def norm(x):return max(abs(mp.mpf(p)) for p in bnds(abs(x)))
root=[iv.exp(C(0,iv.pi*I(k)/36)) for k in range(72)]
k=env['x']; ex=k.copy();ex[:,0]=12*k[:,0]+6+2*k[:,1];ex[:,1:]=12*k[:,1:]
m=-F(Fraction(1,5184))
tab=[]; rmax=mp.mpf(0)
for u in ex:
 cc=[root[j%72] for j in u]
 S=[v.imag for v in cc];A=m+sum(1-v.real for v in cc);D=A*A+sum(v*v for v in S)
 assert D.a>0
 # Anti-periodic screw shift D_f G_f = I exactly before numeric enclosure
 v=[A/D]+[s/D for s in S]
 checks=[A*v[0]+sum(x*y for x,y in zip(S,v[1:]))-1]
 checks += [A*v[j+1]-S[j]*v[0] for j in range(4)]
 checks += [S[j]*v[k+1]-S[k]*v[j+1] for j in range(4) for k in range(j+1,4)]
 assert all(x.a<=0<=x.b for x in checks)
 rmax=max(rmax,*(norm(q) for q in checks))
 tab.append(v)
assert rmax<mp.mpf('1e-34')
xx=k[env['I']]
GAMMA=env['GAMMA']
from functools import lru_cache
@lru_cache(None)
def G(d):
 e=ex@np.array(d)
 v=[C(0)]*5
 for t,j in zip(tab,e):
  q=root[j%72]
  for b in range(5):v[b]+=q*t[b]
 out=[[sum(((v[0] if i==j else 0),)+tuple(z(-1j*GAMMA[g,i,j])*v[g+1] for g in range(4) if GAMMA[g,i,j]))/1296 for j in range(4)] for i in range(4)]
 return out
KG=GAMMA[1]; sp=[]
for w in [-1,1]:
 sp.append([[z(KG[i,j+2])*w/iv.sqrt(I(2)) if i<2 else (1/iv.sqrt(I(2)) if i==j+2 else 0) for j in range(2)] for i in range(4)])
# sparse columns and rows with explicit exact projected-spin convention
nc=len(xx)*12; P=36
def sparse_env(U):
 return [[(int(i),z(U[i,j])) for i in np.flatnonzero(U[:,j])] for j in range(U.shape[1])]
def mk(src,end):
 L=[[] for _ in range(P)]; R=[[] for _ in range(P)]
 for h in range(3):
  for w,(u,v) in enumerate([(src[h],end[h]),(end[h],src[h])]):
   u=np.searchsorted(env['I'],u);v=np.searchsorted(env['I'],v)
   for j,c,i in __import__('itertools').product(range(2),range(3),range(4)):
    o=12*h+6*w+3*j+c
    if sp[w][i][j]:
     L[o].append((12*u+3*i+c,sp[w][i][j]));R[o].append((12*v+3*i+c,sp[w][i][j]))
 return L,R
def ct(v):
 return [[(i,z.conjugate() if isinstance(z,complex) else C(z.real,-z.imag)) for i,z in q] for q in v]
def dot(a,b):
 s=C(0)
 for u,w in a:
  for v,z in b:
   if u%3==v%3:
    x,y=u//12,v//12
    s+=w*G(tuple(xx[x]-xx[y]))[u//3%4][v//3%4]*z
 return s
def batch(L,R):return [[dot(a,b) for b in R] for a in L]
LL,RR=mk(env['src'],env['end']); RR=ct(RR)
B0=[sparse_env(x) for x in env['B0']]
B3=[sparse_env(x.T) for x in env['B3']]
K=batch(RR,LL)
def mix(b,v):
 return [[(i,w*c) for x,c in zip(b,v) if c!=0 for i,w in x[j]] for j in range(4)]
def adj(q):
 w,x,y,z=q
 return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
 [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
 [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]
# compare exact quaternion orientation to pinned native off-diagonal convention.
test=np.array([.5,.5,.5,.5]); mm=env['adjoint'](test)
for i in range(3):
 for j in range(3):assert mp.mpf(bnds(adj(list(map(I,test)))[i][j])[0])==mm[i,j]
def obs(R):
 S=[]
 RR=[]
 for q in [Q,s,R]:
  B=adj(q)
  for w in [0,1]:
   for o in range(6):
    ix=len(S);j=o%3;u=ix-j
    ds=[int(j==k)-(B[k][j] if w else B[j][k]) for k in range(3)]
    S.append([sum(ds[k]*K[u+k][t] for k in range(3))+int(ix==t) for t in range(P)])
    RR.append([sum(ds[k]*RB[u+k][t] for k in range(3)) for t in range(4)])
 for i in range(P): S[i]+=RR[i]
 det=C(1)
 for i in range(P):
  p=max(range(i,P),key=lambda j:norm(S[j][i]))
  if p!=i:S[i],S[p]=S[p],S[i];det=-det
  d=S[i][i];assert abs(d).a>0
  det*=d
  for j in range(i+1,P):
   z=S[j][i]/d
   for k in range(i+1,P+4): S[j][k]-=z*S[i][k]
 X=[[C(0)]*4 for _ in range(P)]
 for i in reversed(range(P)):
  for k in range(4):X[i][k]=(S[i][P+k]-sum(S[i][j]*X[j][k] for j in range(i+1,P)))/S[i][i]
 tr=C(0)
 for i in range(4):
  for h in range(3):
   tr+=int(GAMMA[0,i,i].real)*R[h+1]*(BB[h][i][i]-sum(LB[h][i][j]*X[j][i] for j in range(P)))
 assert det.real.a>0 and det.imag.a<=0<=det.imag.b
 return -tr.real*iv.sqrt(det.real)/216
phi=(1+iv.sqrt(I(5)))/2
dirs=[]
for j in range(3):
 for l in [-1,1]:
  for r in [-1,1]:
   p=[0,l,r*phi]
   dirs.append([p[(k-j)%3]/iv.sqrt(1+phi*phi) for k in range(3)])
# Six rational scalar nodes. Angular icosahedral exact through degree 5.
nodes=[Fraction(k,5) for k in [-4,-3,-1,1,3,4]]
def scalar_power(n):
 from math import factorial
 num=sum(Fraction(32**j,factorial(j))*haar(n+j) for j in range(185))
 tail=Fraction(32**185,factorial(185))/(1-Fraction(32,186))
 return F(num)+I([0,F(tail).b])
mu=[scalar_power(n) for n in range(6)]
def lw(n):
 p=[Fraction(1)]
 for j,w in enumerate(nodes):
  if j==n:continue
  u=[Fraction(0)]*(len(p)+1)
  for i,c in enumerate(p):u[i]-=w*c/(nodes[n]-w);u[i+1]+=c/(nodes[n]-w)
  p=u
 return sum(F(c)*m for c,m in zip(p,mu))/mu[0]
def run(index):
 global Q,s,RB,LB,BB
 l,r,u=map(F,pts[index]); q=[l,iv.sqrt(1-l*l),I(0),I(0)];s=[r,u/q[1],iv.sqrt(1-r*r-(u/q[1])**2),I(0)]
 B=mix(B0,q[1:]); RB=batch(RR,B)
 LB=[batch(b,LL) for b in B3]; BB=[batch(b,B) for b in B3]
 Q=q
 out=I(0)
 for n in range(3,6):
  xr=F(nodes[n]); ar=iv.sqrt(1-xr*xr)
  val=sum(obs([xr]+[ar*w for w in v]) for v in dirs)/12
  if not a.batch:print('row',n,bnds(val),time.monotonic()-t,flush=True)
  out+=(lw(n)-lw(5-n))*val
 lid,hid=bnds(out); lo,hi=exact(out.a),exact(out.b)
 assert hi-lo<Fraction(1,10**35)
 print(json.dumps({'index':index,'point':[str(q) for q in pts[index]],'post_r_interval':[str(lo),str(hi)],'display':[lid,hid],'max_mode_residual_coefficient_outer':str(rmax),'width':str(mp.mpf(hid)-mp.mpf(lid)),'seconds':time.monotonic()-t}),flush=True)
if a.batch:
 off,step=a.batch
 assert 0<=off<step
 for index in range(off,len(pts),step):run(index)
else:run(a.index)
