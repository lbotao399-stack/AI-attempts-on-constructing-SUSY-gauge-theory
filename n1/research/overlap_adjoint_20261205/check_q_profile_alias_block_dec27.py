"""All literal q profile Hessian aliases of one ideal L3,Nc4 gauge block; exact internal AP grid, numerical derivative."""
import numpy as np,itertools as it,sys,runpy,time
from pathlib import Path
from math import pi
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
m=runpy.run_path(str(helper)); G=m['G'];Ga=m['Gamma'];I=m['I'];spec=m['spec']
L=3;Nc=4;Nf=L*Nc;J=6
al=np.array(list(it.product(range(-1,2),repeat=4)));p=np.array([pi/2,0,0,0]);kgrid=(p+2*pi*al)/L;alpha=np.array([0.,1.,0.,0.])
internal=np.array(list(it.product(*[2*pi*(np.arange(Nf)+.5)/Nf]*4)))
def allvert(k,p):
 theta=k+p[None,:]/2
 return Ga@(np.cos(theta)[:,:,None,None]*G[None,:,:,:]-1j*np.sin(theta)[:,:,None,None]*I[None,None,:,:])
def ordered_all(k,p,q):
 E=[spec(k+p+q),spec(k+q),spec(k)]; A=allvert(k+q,p);B=allvert(k,q)
 out=np.zeros((4,4),complex)
 for r,s,t in it.product(range(2),repeat=3):
  ind=(r,s,t)
  if r==s==t:continue
  minority=1 if sum(ind)==1 else 0;j=ind.index(minority);u,v=[n for n in range(3)if n!=j]
  x=[(2*ind[n]-1)*E[n][0]for n in range(3)]
  d=2*(2*minority-1)/((x[j]-x[u])*(x[j]-x[v]))
  A0=(E[0][1][r][:,None]@A)@E[1][1][s][:,None]
  B0=B@E[2][1][t][:,None]
  out+=np.einsum('b,bmij,bnji->mn',d,A0,B0,optimize=True)
 return out
def fullH(p,q):
 total=np.zeros((4,4),complex)
 for i in range(0,len(internal),512):
  b=internal[i:i+512]
  total+=ordered_all(b,p,q)+ordered_all(b,q,p).T
 return total/len(internal)
# Color factor -2 times nu's -1/2 =1. Same-link seagull trace identically zero:
# opposite-sign f[1] weights coincide, one-H terms cancel, remaining trace Gamma with <=3 gamma factors.
# Representatives: keep axis1 alias, absolute axis2, sorted absolute aliases in axes3,4.
def representative(l):
 return (int(l[0]),abs(int(l[1])),*sorted([abs(int(l[2])),abs(int(l[3]))]))
reps=sorted(set(representative(l)for l in al))
# Build symmetry rep->target, fixing axis1 and mapping profile axis2 to ± itself.
def transform(rep,target):
 for swap in [False,True]:
  perm=[0,1,3,2] if swap else [0,1,2,3]
  for ss in it.product([-1,1],repeat=3):
   signs=np.array([1,*ss]);R=np.zeros((4,4));R[np.arange(4),perm]=signs
   if np.array_equal(R@np.array(rep),target):return R
 raise RuntimeError
data={};t0=time.time()
for rep in reps:
 k=(p+2*pi*np.array(rep))/L
 D=[]
 for ep in [.01,.005]:
  D.append((fullH(k,ep*alpha-k)-fullH(k,-ep*alpha-k))/(2*ep))
 ans=(4*D[1]-D[0])/3
 data[rep]=ans
 print('rep',rep,'norm',np.linalg.norm(ans),'R-correction',np.linalg.norm(ans-D[-1]),'elapsed',round(time.time()-t0,1),flush=True)
Q=[]
for l,k in zip(al,kgrid):
 rep=representative(l);R=transform(rep,l);Dm=np.linalg.det(R)*R[1,1]*(R@data[rep]@R.T)
 Db=np.exp(-.5j*(k[:,None]-k[None,:]))*Dm
 Q.append(1j*Db/L)
Q=np.array(Q)
errH=max(np.linalg.norm(z-z.conj().T)for z in Q);errG=max(np.linalg.norm((np.exp(1j*k)-1)@z)for k,z in zip(kgrid,Q))
print('all aliases',len(Q),'reps',len(reps),'Hermiticity',errH,'gradient residual',errG,'max norm',max(map(np.linalg.norm,Q)),flush=True)
# Compare one directly-computed nonrepresentative to transformed result.
l=np.array([0,-1,-1,0]);idx=np.where(np.all(al==l,axis=1))[0][0];k=kgrid[idx]
D=[]
for ep in [.01,.005]:D.append((fullH(k,ep*alpha-k)-fullH(k,-ep*alpha-k))/(2*ep))
direct=1j/L*np.exp(-.5j*(k[:,None]-k[None,:]))*(4*D[1]-D[0])/3
errS=np.linalg.norm(direct-Q[idx]);print('direct symmetry check',errS,flush=True)
# Numeric derivative not exact; tolerances reflect finite-difference Richardson.
assert max(errH,errG,errS)<2e-7
np.savez(Path(__file__).with_name('q_profile_alias_block_dec27.npz'),Q=Q,aliases=al,k=kgrid,p=p,L=L,Nc=Nc,J=J)
