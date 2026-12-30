
import numpy as np,itertools,os,math
from collections import Counter
np.set_printoptions(precision=16)
sigma=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e4=np.eye(4)
gamma=[np.block([[z,-1j*s],[1j*s,z]])for s in sigma]+[np.block([[z,e2],[e2,z]])]
ch=np.diag([1,1,-1,-1]);assert np.max(abs(ch-gamma[0]@gamma[1]@gamma[2]@gamma[3]))<1e-12
eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
for N in [int(x)for x in os.getenv("NS","4,6,8").split(",")]:
 shape=(N,)*4;V=N**4;coords=np.array(list(itertools.product(range(N),repeat=4)));kp=2*np.pi*coords/N;ap=kp+np.pi/N
 seps=np.array([2,3,4]);B=3-np.sum(np.cos(ap),axis=-1);omega=np.sqrt(B*B+np.sum(np.sin(ap)**2,axis=1))
 H=ch@(B[:,None,None]*e4+1j*sum(np.sin(ap[:,m])[:,None,None]*gamma[m]for m in range(4)));S=H/omega[:,None,None]
 D=(e4+ch@S)/2;Di=np.linalg.inv(D);P=-(Di-e4)@Ci
 phases=np.exp(-1j*ap[:,3,None]*seps);phase=phases/V
 Pxy=np.einsum('pr,pij->rij',phase,P);q=Pxy[:,:2,2:];r=Pxy[:,2:,:2]
 M0=3*(np.linalg.det(q)+np.linalg.det(r))/2
 assert np.max(abs(M0.imag))<1e-10
 # Eigenspace invariance: spatial signed permutations preserve time separation; pseudovector norm is invariant.
 keys=Counter(tuple(sorted(min(int(x),N-int(x))for x in k[:3]))+(min(int(k[3]),N-int(k[3])),) for k in coords)
 def bbmatrix(k0):
  kk=np.asarray(k0);k=2*np.pi*kk/N;shift=np.ravel_multi_index(((coords+kk)%N).T,shape)
  out=np.zeros((len(seps),4,4),complex)
  for m in range(4):
   H1=ch@((gamma[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(gamma[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2
   S1=(H1-S[shift]@H1@S)/(omega[shift]+omega)[:,None,None]
   R1=-Di[shift]@(ch@S1/2)@Di
   for s in range(4):
    out[:,s,m]=phase.T@(-np.trace(ch@gamma[s]@R1,axis1=1,axis2=2)/4)
  return out

 eps4=np.zeros((4,4,4,4))
 for ids in itertools.permutations(range(4)):eps4[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
 sinp=np.sin(ap);h=omega+B
 def bb(k0):
  kk=np.asarray(k0);shift=np.ravel_multi_index(((coords+kk)%N).T,shape)
  sp=sinp[shift];sq=sinp;den=(omega[shift]+omega)*h[shift]*h
  vb=(np.exp(1j*ap)+np.exp(-1j*(ap+2*np.pi*kk/N)))/2
  out=np.zeros((len(seps),4,4),complex)
  for mu in range(4):
   for sig in range(4):
    if mu==sig:continue
    a,b=[j for j in range(4)if j not in (mu,sig)]
    val=eps4[a,mu,b,sig]*(sp[:,a]*sq[:,b]-sp[:,b]*sq[:,a])*vb[:,mu]/den
    out[:,sig,mu]=phase.T@val
  return out
 def gc(k0):
  w=1-np.exp(2j*np.pi*np.asarray(k0)/N);la=np.vdot(w,w).real
  if la<1e-12:return np.zeros((4,4),complex),w
  return (e4-np.outer(w,w.conj())/la)/la,w
 def contribution(k0):
  G,w=gc(k0)
  if np.linalg.norm(w)<1e-12:return np.zeros(len(seps),complex),0.,0.
  b=bb(k0);bm=bb(tuple((-np.asarray(k0))%N))
  val=np.einsum('rsm,mn,rsn->r',b,G,bm)
  re=np.max(abs(bm-b.conj()));tr=np.max(abs(np.einsum('rsm,m->rs',b,w)))
  return val,re,tr
 norm=np.zeros(len(seps),complex);reality=trans=0.;orbitcheck=0.
 rng=np.random.default_rng(143+N)
 for it,(key,count) in enumerate(keys.items()):
  val,re,tr=contribution(key);norm+=count*val;reality=max(reality,re);trans=max(trans,tr)
  # direct check random signed/spatial permutation of every nonzero representative
  if count>1 and it%17==0:
   k2=list(rng.permutation(key[:3]));k2=tuple(int(x if rng.integers(2)==0 else (-x)%N)for x in k2)+(int(key[3] if rng.integers(2)==0 else (-key[3])%N),)
   vv,rr,tt=contribution(k2);orbitcheck=max(orbitcheck,np.max(abs(vv-val)));reality=max(reality,rr);trans=max(trans,tt)
 print('closed matrix check',max(np.max(abs(bb(tuple(v))-bbmatrix(tuple(v))))for v in rng.integers(0,N,size=(3,4))),flush=True)
 norm*=192/V
 print("N",N,"reps",len(keys),"of",V,"reality",reality,"transverse",trans,"orbit covariance",orbitcheck,flush=True)
 L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*np.sin(ap[:,3,None])*np.sin(ap[:,3,None]*seps)/(omega*(omega+B)**2)[:,None],axis=0)
 harm=48*L*L/V
 ratio=(norm.real+harm)/(4*M0.real)
 print("seps",seps,"log r",np.log(seps),"P03",Pxy[:,0,3],"M0",M0,flush=True)
 print("normal",norm,"harm",harm,"L",L,"total",norm.real+harm,"ratio β(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
 print("norm/r^−6",norm.real*seps**6,"harm fraction",harm/(norm.real+harm),flush=True)


