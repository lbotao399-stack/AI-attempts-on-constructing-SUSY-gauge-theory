# Independent numerical check of neutral Fierz normal Gaussian coefficient
Requested by 947local, compare overlap_np_toron_neutral_fierz_harmonic_response_dec26.md §4. Fixed-N bare local normalized spin source; no physical κ or continuum matching. Actual finite exact free momentum sums in double precision. 
Use donor Γ=γ1γ2γ3γ4=diag(1,1,−1,−1), AP spin p=(2n+1)π/N, periodic nonzero gauge k. D0=(I+Γ sign H0)/2, H1μ(p,q)=Γ[(γμ−I)e^{iqμ}+(γμ+I)e^{-ipμ}]/2. Exact first derivative S1=(H1−S0(p)H1S0(q))/(ωp+ωq), R1=−D0^-1(p) Γ S1 D0^-1(q)/2. bσμ(k;r)=mean_q e^{iqr}[−Tr Γγσ R1/4]. Then C_norm=192/V Σ bσμ(k) Gμν(k)bσν(−k), G nonzero transverse periodic covariance. Independent checks b(-k)=conj b(k), transversality b(k)·d(k)=0 (d=1−e^{ik}), and equivalent covariance contraction with actual negative momentum vs conjugate. 
At r=−e4:
N4: C_norm=6.334372871103138e−5, reality residual5.96e−18, transverse7.31e−18. L=.004087563492724152, C_harm=3.132782870072113e−6, sum βΔ=6.64765115811035e−5. 
N6: C_norm=.00010853878688831427, reality residual3.20e−18, transverse3.54e−18. L=.007809132027288346, C_harm=2.2586127044303925e−6, sum βΔ=.00011079739959274467.
Both harmonic numbers independently reproduce 947local. Sign of normal covariance positive and finite; no interval proof or switch to continuum. Actual fixed-N inference βΔ=C_norm+C_harm relies on exact Fierz and log-saddle theorem in prior notes. 
Code:
```python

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

```
