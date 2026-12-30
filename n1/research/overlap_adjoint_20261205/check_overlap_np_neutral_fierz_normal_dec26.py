
import numpy as np,itertools,os
sigma=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e4=np.eye(4)
gamma=[np.block([[z,-1j*s],[1j*s,z]])for s in sigma]+[np.block([[z,e2],[e2,z]])]
ch=np.diag([1,1,-1,-1]);assert np.max(abs(ch-gamma[0]@gamma[1]@gamma[2]@gamma[3]))<1e-12
for N in [4,6]:
 shape=(N,)*4;V=N**4;coords=np.array(list(itertools.product(range(N),repeat=4)));kp=2*np.pi*coords/N;ap=kp+np.pi/N
 B=3-np.sum(np.cos(ap),axis=-1);omega=np.sqrt(B*B+np.sum(np.sin(ap)**2,axis=1))
 H=ch@(B[:,None,None]*e4+1j*sum(np.sin(ap[:,m])[:,None,None]*gamma[m]for m in range(4)));S=H/omega[:,None,None]
 D=(e4+ch@S)/2;Di=np.linalg.inv(D)
 bs=np.zeros((V,4,4),complex);cov=np.zeros((V,4,4),complex)
 phase=np.exp(-1j*ap[:,3])
 for k in range(V):
  w=1-np.exp(1j*kp[k]);la=np.vdot(w,w).real
  if la<1e-12:continue
  cov[k]=(e4-np.outer(w,w.conj())/la)/la
  shift=np.ravel_multi_index(((coords+coords[k])%N).T,shape)
  for m in range(4):
   H1=ch@((gamma[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(gamma[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+kp[k,m]))[:,None,None])/2
   S1=(H1-S[shift]@H1@S)/(omega[shift]+omega)[:,None,None]
   R1=-Di[shift]@(ch@S1/2)@Di
   for s in range(4):
    bs[k,s,m]=np.mean(phase*(-np.trace(ch@gamma[s]@R1,axis1=1,axis2=2)/4))
 neg=np.ravel_multi_index(((-coords)%N).T,shape)
 norm=192/V*np.einsum('ksm,kmn,ksn->',bs,cov,bs[neg]);norm_alt=192/V*np.einsum('ksm,kmn,ksn->',bs,cov,bs.conj())
 print("N",N,"reality",np.max(abs(bs[neg]-bs.conj())),"transverse",np.max(abs(np.einsum('ksm,km->ks',bs,1-np.exp(1j*kp)))),"norm",norm,"alt",norm_alt,flush=True)
 L=np.mean(np.cos(ap[:,0])*np.cos(ap[:,1])*np.sin(ap[:,3])**2/(omega*(omega+B)**2))
 harm=48*L*L/V
 print("harm",harm,"L",L,"total",norm+harm,flush=True)

