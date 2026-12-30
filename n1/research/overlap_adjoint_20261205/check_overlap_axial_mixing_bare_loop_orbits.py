import runpy,numpy as np,itertools as it,sys
from pathlib import Path
from math import pi
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py'))); G=m['G'];Gam=m['Gamma'];I=m['I'];spec=m['spec'];vert=m['vert'];ordered=m['ordered']
def S0(p):
 w=3-np.sum(np.cos(p)); W=w*I+1j*sum(np.sin(p[i])*G[i] for i in range(4))
 D=(I+W/np.sqrt(w*w+np.sum(np.sin(p)**2)))/2
 return np.linalg.inv(D)-I,np.linalg.inv(D)
def one(p,k,mu):
 eo,Eo=spec((p+k)[None]);ei,Ei=spec(p[None]); a=vert(p[None],k,mu)[0]
 X=sum(Eo[s][0]@a@Ei[1-s][0] for s in range(2))*2/(eo[0]+ei[0])
 return Gam@X/2
def two_ord(p,k,l,mu,nu):
 E=[spec((p+k+l)[None]),spec((p+l)[None]),spec(p[None])]
 a,b=vert((p+l)[None],k,mu)[0],vert(p[None],l,nu)[0]
 Y=np.zeros((4,4),complex)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minority=1 if sum(inds)==1 else 0; j=inds.index(minority); u,v=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0][0] for n in range(3)]
  d=2*(2*minority-1)/((x[j]-x[u])*(x[j]-x[v]))
  Y+=d*(E[0][1][r][0]@a@E[1][1][s][0]@b@E[2][1][t][0])
 return Gam@Y/2
def two(p,k,l,mu,nu):
 X=two_ord(p,k,l,mu,nu)+two_ord(p,l,k,nu,mu)
 if mu==nu:
  eo,Eo=spec((p+k+l)[None]);ei,Ei=spec(p[None])
  t=p[mu]+(k[mu]+l[mu])/2
  a=Gam@(1j*G[mu]*np.sin(t)-np.cos(t)*I)
  X+=Gam@sum(Eo[s][0]@a@Ei[1-s][0] for s in range(2))/(eo[0]+ei[0])
 return X
def hat2(k):return 4*np.sum(np.sin(k/2)**2)
def Qcache(N,sp,P):
 cache={}
 def direct(j):
  k=2*pi*np.array(j)/N;l=P-k
  return np.array([[np.mean(ordered(sp,k,l,mu,nu)+ordered(sp,l,k,nu,mu)) for nu in range(4)] for mu in range(4)]).conj()
 def get(k):
  j=np.rint(k*N/(2*pi)).astype(int)
  js=j.copy();js[1:]=np.where(js[1:]>=N//2,js[1:]-N,js[1:])
  perm=sorted(range(1,4),key=lambda i:abs(js[i])); ref=(int(j[0]),)+tuple(abs(int(js[i])) for i in perm)
  if ref not in cache:cache[ref]=direct(ref)
  R=np.zeros((4,4),int);R[0,0]=1
  for ii,i in enumerate(perm,1):R[i,ii]=1 if js[i]>=0 else -1
  shift=(j-R@np.array(ref))//N
  assert np.array_equal(j,R@np.array(ref)+N*shift)
  s=(-1.)**shift
  Q=round(np.linalg.det(R))*(R@cache[ref]@R.T)*s[:,None]*s[None,:]
  return Q
 return get,direct,cache
def run(N):
 P=np.array([2*pi/N,0,0,0]);p=np.array([-pi/N,pi/N,pi/N,pi/N]);po=p+P
 S_i,B_i=S0(p); S_o,B_o=S0(po); A_i=np.linalg.inv(S_i);A_o=np.linalg.inv(S_o)
 axial=-(A_o@Gam+Gam@A_i)
 sp=np.array(list(it.product(*[2*pi*(np.arange(N)+.5)/N]*4)))
 gauges=np.array(list(it.product(*[2*pi*np.arange(N)/N]*4)))
 getQ,directQ,cache=Qcache(N,sp,P)
 V=0j*np.zeros((4,4)); nat=0j*np.zeros((4,4)); adj=0j*np.zeros((4,4))
 err=0
 for ik,k in enumerate(gauges):
  l=P-k; d=hat2(k)*hat2(l)
  if d<1e-15:continue
  Q=getQ(k)
  if ik%37==0:
   Q0=directQ(np.rint(k*N/(2*pi)).astype(int));assert np.max(abs(Q-Q0))<3e-13,(N,ik,np.max(abs(Q-Q0)))
  err=max(err,np.max(abs((2*np.sin(k/2))@Q)),np.max(abs(Q@(2*np.sin(l/2)))))
  _,Bk=S0(p+k);_,Bl=S0(p+l)
  for mu,nu in it.product(range(4),repeat=2):
   q=Q[mu,nu]
   if abs(q)<1e-15:continue
   seq=one(p+l,k,mu)@Bl@one(p,l,nu)+one(p+k,l,nu)@Bk@one(p,k,mu)
   sea=two(p,k,l,mu,nu)
   weight=-q/d/N**4
   nat+=weight*(A_o@B_o@seq@B_i@A_i)
   adj+=weight*(-A_o@B_o@sea@B_i@A_i)
  if ik%100==0: print('progress',N,ik,flush=True)
 V=nat+adj
 proj=lambda Z: np.vdot(axial,Z)/np.vdot(axial,axial)
 print('Q reps',len(cache),flush=True)
 print('N',N,'axial projection total / g^4',proj(V),'seq',proj(nat),'seagull',proj(adj),'ward Q residual',err,'matrix residual',np.linalg.norm(V-proj(V)*axial),flush=True)
 for mu in range(4):print('component',mu,np.trace((1j*G[mu]@Gam).conj().T@V)/4,flush=True)
for N in map(int,sys.argv[1:]):run(N)

