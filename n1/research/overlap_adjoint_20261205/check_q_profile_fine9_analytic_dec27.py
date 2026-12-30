"""Analytic q profile derivative on entire ideal fine6 periodic momentum grid, exact AP loop."""
import numpy as np,itertools as it,sys,runpy,time,multiprocessing as mp
from pathlib import Path
from math import pi
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
m=runpy.run_path(str(helper));G=m['G'];Ga=m['Gamma'];I=m['I'];spec=m['spec']
L=3;Nc=3;Nf=L*Nc;J=6
al=np.array(list(it.product(range(-1,2),repeat=4)));p=np.array([pi/2,0,0,0]);kgrid=(p+2*pi*al)/L;AX=1
internal=np.array(list(it.product(*[2*pi*(np.arange(Nf)+.5)/Nf]*4)))
def specjet(k,flag):
 e,E=spec(k)
 if not flag:return e,E,np.zeros_like(e),[np.zeros_like(x)for x in E]
 w=3-np.sum(np.cos(k),axis=1);ep=np.sin(k[:,AX])*(w+np.cos(k[:,AX]))/e
 H=Ga@(w[:,None,None]*I+1j*np.einsum('ni,ijk->njk',np.sin(k),G))
 Hp=Ga@(np.sin(k[:,AX,None,None])*I+1j*np.cos(k[:,AX,None,None])*G[AX])
 sp=Hp/e[:,None,None]-H*(ep/e**2)[:,None,None]
 return e,E,ep,[-sp/2,sp/2]
def vertjet(k,p,scale):
 theta=k+p[None,:]/2
 V=Ga@(np.cos(theta)[:,:,None,None]*G[None,:,:,:]-1j*np.sin(theta)[:,:,None,None]*I[None,None,:,:])
 Vp=np.zeros_like(V)
 Vp[:,AX]=scale*Ga@(-np.sin(theta[:,AX,None,None])*G[AX]-1j*np.cos(theta[:,AX,None,None])*I)
 return V,Vp
def ordered_deriv_all(k,p,q,first_variable):
 # p first ordered vertex, q second (incoming acts by q then p); total momentum varies in AX.
 # first_variable=True means p varies; otherwise q varies.
 E=[specjet(k+p+q,True),specjet(k+q,not first_variable),specjet(k,False)]
 A,Ap=vertjet(k+q,p,.5 if first_variable else 1.)
 B,Bp=vertjet(k,q,0. if first_variable else .5)
 out=np.zeros((4,4),complex)
 for r,s,t in it.product(range(2),repeat=3):
  ind=(r,s,t)
  if r==s==t:continue
  minority=1 if sum(ind)==1 else 0;j=ind.index(minority);u,v=[n for n in range(3)if n!=j]
  x=[(2*ind[n]-1)*E[n][0]for n in range(3)];xp=[(2*ind[n]-1)*E[n][2]for n in range(3)]
  d=2*(2*minority-1)/((x[j]-x[u])*(x[j]-x[v]))
  dp=-d*((xp[j]-xp[u])/(x[j]-x[u])+(xp[j]-xp[v])/(x[j]-x[v]))
  Eo,Em,Ei=E[0][1][r][:,None],E[1][1][s][:,None],E[2][1][t][:,None]
  Eop,Emp,Eip=E[0][3][r][:,None],E[1][3][s][:,None],E[2][3][t][:,None]
  A0=Eo@A@Em;B0=B@Ei
  A1=Eop@A@Em+Eo@Ap@Em+Eo@A@Emp
  B1=Bp@Ei+B@Eip
  out+=np.einsum('b,bmij,bnji->mn',dp,A0,B0,optimize=True)
  out+=np.einsum('b,bmij,bnji->mn',d,A1,B0,optimize=True)
  out+=np.einsum('b,bmij,bnji->mn',d,A0,B1,optimize=True)
 return out
def exact_deriv(k):
 total=np.zeros((4,4),complex)
 for i in range(0,len(internal),512):
  b=internal[i:i+512]
  total+=ordered_deriv_all(b,k,-k,False)+ordered_deriv_all(b,-k,k,True).T
 return total/len(internal)

mom=np.array(list(it.product(range(-(Nf//2),Nf//2+1),repeat=4)));dirs=[0,2,3]
def rep(l):
 r=np.zeros(4,int);r[AX]=abs(l[AX]);r[dirs]=sorted(abs(l[dirs]));return tuple(r)
reps=sorted(set(rep(l)for l in mom))
def wrap(n):return (n+Nf//2)%Nf-Nf//2
def find_transform(r,t):
 r=np.array(r)
 for perm3 in it.permutations(dirs):
  perm=np.arange(4);perm[dirs]=perm3
  for ss in it.product([-1,1],repeat=4):
   R=np.zeros((4,4));R[np.arange(4),perm]=ss
   if np.array_equal(wrap((R@r).astype(int)),t):
    phase=np.array([ss[i]*np.exp(-2j*pi*r[perm[i]]/Nf) if ss[i]<0 else 1 for i in range(4)])
    T=np.zeros((4,4),complex);T[np.arange(4),perm]=phase
    return R,T
 raise RuntimeError(r,t)
data={};t0=time.time()
def worker(r):
 k=2*pi*np.array(r)/Nf;Dm=exact_deriv(k)
 return r,1j/L*np.exp(-.5j*(k[:,None]-k[None,:]))*Dm
pool=mp.Pool(3)
for j,(r,v) in enumerate(pool.imap_unordered(worker,reps)):
 data[r]=v
 if j%10==0:print('rep',j,len(reps),r,'norm',np.linalg.norm(data[r]),'elapsed',round(time.time()-t0,1),flush=True)
Q=[]
for l in mom:
 r=rep(l);R,T=find_transform(r,l);Q.append(np.linalg.det(R)*R[AX,AX]*(T.conj()@data[r]@T.T))
Q=np.array(Q);kgrid=2*pi*mom/Nf
errH=max(np.linalg.norm(z-z.conj().T)for z in Q);errG=max(np.linalg.norm((np.exp(1j*k)-1)@z)for k,z in zip(kgrid,Q))
errS=0.
for l in [np.array([-3,-1,2,0]),np.array([1,-2,-3,1]),np.array([0,-3,0,2])]:
 idx=np.where(np.all(mom==l,axis=1))[0][0];k=kgrid[idx]
 direct=1j/L*np.exp(-.5j*(k[:,None]-k[None,:]))*exact_deriv(k)
 errS=max(errS,np.linalg.norm(direct-Q[idx]))
 print('direct check',l,np.linalg.norm(direct-Q[idx]),flush=True)
print('universal analytic q',len(Q),'reps',len(reps),'Hermiticity',errH,'gradient',errG,'direct sym',errS,flush=True)
assert max(errH,errG,errS)<1e-12
np.savez(Path(__file__).with_name('q_profile_fine9_analytic_dec27.npz'),Q=Q,mom=mom,L=L,Nc=Nc,J=J)
