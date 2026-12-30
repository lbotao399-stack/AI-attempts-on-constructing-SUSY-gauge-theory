"""Analytic first external-profile derivative of full ideal literal q Hessian alias block."""
import numpy as np,itertools as it,sys,runpy,time
from pathlib import Path
from math import pi
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
m=runpy.run_path(str(helper));G=m['G'];Ga=m['Gamma'];I=m['I'];spec=m['spec']
L=3;Nc=4;Nf=L*Nc;J=6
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
def rep(l):return (int(l[0]),abs(int(l[1])),*sorted([abs(int(l[2])),abs(int(l[3]))]))
reps=sorted(set(rep(l)for l in al))
def transform(r,t):
 for swap in [False,True]:
  perm=[0,1,3,2]if swap else [0,1,2,3]
  for ss in it.product([-1,1],repeat=3):
   signs=np.array([1,*ss]);R=np.zeros((4,4));R[np.arange(4),perm]=signs
   if np.array_equal(R@np.array(r),t):return R
 raise RuntimeError
data={};t0=time.time()
for r in reps:
 k=(p+2*pi*np.array(r))/L;data[r]=exact_deriv(k)
 print('analytic rep',r,'norm',np.linalg.norm(data[r]),'elapsed',round(time.time()-t0,1),flush=True)
Q=[]
for l,k in zip(al,kgrid):
 r=rep(l);R=transform(r,l);Dm=np.linalg.det(R)*R[1,1]*(R@data[r]@R.T)
 Q.append(1j/L*np.exp(-.5j*(k[:,None]-k[None,:]))*Dm)
Q=np.array(Q)
errH=max(np.linalg.norm(z-z.conj().T)for z in Q);errG=max(np.linalg.norm((np.exp(1j*k)-1)@z)for k,z in zip(kgrid,Q))
l=np.array([0,-1,-1,0]);idx=np.where(np.all(al==l,axis=1))[0][0];k=kgrid[idx]
direct=1j/L*np.exp(-.5j*(k[:,None]-k[None,:]))*exact_deriv(k)
errS=np.linalg.norm(direct-Q[idx]);old=np.load(Path(__file__).with_name('q_profile_alias_block_dec27.npz'))['Q']
errFD=max(np.linalg.norm(a-b)for a,b in zip(Q,old))
print('analytic all aliases',len(Q),'Hermiticity',errH,'gradient',errG,'direct symmetry',errS,'Richardson max difference',errFD,flush=True)
assert max(errH,errG,errS)<1e-12 and errFD<1e-8
np.savez(Path(__file__).with_name('q_profile_alias_block_analytic_dec27.npz'),Q=Q,aliases=al,k=kgrid,p=p,L=L,Nc=Nc,J=J)
