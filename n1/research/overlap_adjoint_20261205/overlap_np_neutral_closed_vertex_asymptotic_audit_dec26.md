# Independent neutral asymptotic coefficient audit and closed vertex acceleration
Research-only. Independent review of overlap_np_toron_neutral_volume_suppression_dec26.md, exact finite bare neutral coefficient from previous Fierz log-saddle notes. Scope d→∞, d/N→0 for explicit β-first Gaussian coefficient; no diagonal β~logN or physical source normalization claim. 
 
## Exact closed lattice vertex
Write W(p)=A_p=B_p+iγ·s_p, h_p=ω_p+B_p, Ip=D_p^-1=I+V_p with V_p=−iγ·s_p/h_p. Bμ(p,q)=b_s I+b_v γμ, b_v=(e^{iqμ}+e^{-ipμ})/2; sharp conjugation Γ Bμ Γ=b_s I−b_vγμ. Then D1=[Bμ−A_p Bμ^sharp A_q/(ωpωq)]/[2(ωp+ωq)] directly from sign derivative and H0=Γ A_p. Ip A_p/ωp=2I−Ip, similarly at q, hence
 R1 = [(I−V_p) Bμ^sharp (I−V_q)−(I+V_p) Bμ (I+V_q)]/[2(ωp+ωq)].
Only grade3 part is −b_v V_p γμ V_q/(ωp+ωq). Thus exact coefficient in R1=Σγv+Γγw is
 wσμ(p,q)= b_v ε_{ρμτσ} sin pρ sin qτ /[(ωp+ωq) h_p h_q].
No numerical differentiation or expansion beyond exact first variation. Verified against full matrix inverse/Fréchet formula at random k all tested sizes: max b differences N4 2.28e−18, N6 1.23e−18, N8 9.25e−19, N10 6.32e−19, N12 6.51e−19. Reality and transverse checks ≤6.42e−17,9.80e−18 (N12). 
Time reflection reduces orbit count further: R†=ΓRΓ=−R by GW; with real vector and pseudovector coefficients (γ Hermitian, Γγ antihermitian), w_{yx}^{ba}=w_{xy}^{ab}. Linear normal response uses antisymmetric ad A color, hence b(k;−r)=−exp(i k·r)b(k;r). Squared response invariant under r→−r, so time reflection k4→−k4 preserves orbit scalar. Combine with spatial signed permutations. N4,6,8,10,12 reps 30,80,175,336,588 respectively versus N⁴. Independent random signed permutations and time reflections checked sampled orbits. Finite scalar covariance errors≤1.42e−20 (N12). 
   
## Independent audit of leading coefficient and harmonic suppression
ACCEPT for explicit iterated finite Gaussian coefficient. At small p,q, h_p≈p²/2, b_v≈1, ωp+ωq≈2. Thus w≈+2 ε_{ρμτσ} pρ qτ/(p²q²)=+2 ε kρqτ/(p²q²). At endpoint q=0, ∫ e^{-iq4d} q4/q² d⁴q/(2π)^4=i∂_d(1/(4π²d²))=−i/(2π²d³). Gives −i ε_{ρμ4σ}kρ/(π²κ² d³). At p=q+k=0, pρqτ≈−pρkτ; antisymmetry swaps ρ,τ and yields same sign, with phase e^{ik4d}. Thus (1+e^{ik4d}) not difference. Epsilon contraction ∑σμ |ε_{ρμ4σ}kρ|²=2|k_spatial|²; transverse leading vector exact, G~projector/κ². Constant part |1+e|²→2; angular average k_sp²/κ²=3/4; sphere factor2π²/(2π)^4=1/(8π²), so leading coefficient192×2×2×3/(32π²)×1/π⁴=72/π⁶.
 
Dyadic proof reviewed: near endpoints q=0,−k, pole order−1 and prefactor O(κ^-1), derivative remainder when freezing O(κ^-2) order0; Fourier bound O(κ^-2 d^-4). Smooth shell/AP Poisson alias O(N^-3) for order−1 pole, times κ^-1. Bulk q≫κ has extra k from exact wedge zero at k=0, derivative bounds κ q^-3, yields b≤κ/d at κd≤1 and b≤1/(κd³) at κd≥1. At mesoscopic k≥1/d, errors relative to nominal scale (not oscillatory value) O(κ+(κd)^-1+(d/N)^3); dyadic radial log yields o(log d). Cos oscillatory term bounded by discrete summation by parts for λd≥1, lowest endpoint one shell O(1). No endpoint sign or log factor gap identified. The finite AP dyadic comparison uses smooth shell aliases, not conditionally convergent absolute lattice image sum.
 
Harmonic L symbol 4p4/p⁴, P symbol −2p4/p² sine transform; inverse Fourier p^-4=−log|x|/(8π²), p^-2=1/(4π²|x|²). L~1/(2π²d), P03~−1/(π²d³), so normalized harmonic contribution to β(1−R)~(d/N)^4 and C_h/C_norm~(π²/6)(d/N)^4/log d. Normalized normal coeff ∼(6/π²)log d, per g² ∼(3/(2π²))log d. These follow in d→∞,d/N→0 only after β-first explicit Gaussian extraction. Actual full regulator scaling and higher-order log resummation remain absent. 
 
## Larger finite data
|N|r|Cnorm|Charm|βΔ|β(1−R)|β(1−R)/ln r|harm %|
|---:|---:|---:|---:|---:|---:|---:|---:|
|8|2|0.0000906340644132|0.00000138967338905|0.0000920237378023|0.0157595852600|0.022736276|1.5101%|
|8|3|0.0000458037935710|0.00000122159135885|0.0000470253849298|0.0672738859489|0.061235330|2.5977%|
|8|4|0.0000320612386723|0.00000112064488595|0.0000331818835582|0.115591543211|0.083381673|3.3773%|
|10|2|0.0000917130810276|6.61131393428e-7|0.0000923742124210|0.0160425122368|0.023144453|0.7157%|
|10|3|0.0000417811913764|5.57382354154e-7|0.0000423385737305|0.0710965184793|0.064714840|1.3165%|
|10|4|0.0000193385826312|4.45751381064e-7|0.0000197843340122|0.169350207148|0.12216035|2.2531%|
|12|2|0.0000922004259859|3.44061939080e-7|0.0000925444879250|0.0161140785654|0.023247701|0.3718%|
|12|3|0.0000410277268409|2.88253606077e-7|0.0000413159804470|0.0715859217715|0.065160314|0.6977%|
|12|4|0.0000168428187693|2.17145288211e-7|0.0000170599640575|0.178856037861|0.12901736|1.2728%|
N10→12 changes in ratio at fixed r2 ≈0.45%, r3≈0.69%, r4≈5.6%; harmonic fraction decreases in each. Asymptotic log slope 6/π²≈.607927, finite ratios/ln r much smaller and strongly distance-dependent, not a numerical verification of asymptotic coefficient. N4 r3 and N6 r4 are AP mirrors; N4 r4 full-period coincident denominator exactly zero, any numerical roundoff ratio invalid. Production table above uses proper r≤N/2. All N4/6/8/10/12 runs completed. 
   
## Exact standalone closed-vertex orbit code
```python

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

```
