# Neutral Fierz normal/harmonic coefficient across separations and isotropic 4⁴/6⁴/8⁴
Research-only. Independent extension of overlap_np_neutral_fierz_normal_coefficient_independent_dec26.md, using actual centered bare neutral sources and fixed-N log-saddle conclusion of overlap_np_toron_neutral_fierz_ward_bridge_dec26.md and harmonic-response note. No continuum, physical Ward current, or κ matching.
 
## Exact finite momentum orbit acceleration
Compute bσμ(k;r) by free AP momentum sum of exact R1 spin pseudovector as in prior note, now all r=1,2,3 at once (phase e^{-ip4 r}). Canonical transverse gauge G(k), C_norm=192/V Σ b(k) G(k) b(−k). On isotropic box, spatial signed permutations preserve x=0 and y=re4. Clifford pseudovector transforms as det(T)T; anchored gauge Fourier link vector transforms with sign and shift phase under reflection, and G covaries accordingly. Thus summed σ/polarization scalar b(k) G(k) b(−k) is invariant. Group periodic k by sorted min(k_i,N−k_i) in spatial three axes, with temporal coordinate k4 untouched. Explicit multiplicity counting: N4 40 reps/256; N6 120/1296; N8 280/4096. For every nontrivial representative independently evaluate one random signed spatial permutation (fixed seed143+N); all orbit scalar errors ≤1.29e−19. Compute b(-k) independently each rep, reality error N4 5.96e−18, N6 2.68e−17, N8 5.90e−17; gauge transverse b·d error ≤1.24e−17. N4/N6 r1 reproduce earlier full direct sums to ~10^-19. No time-reflection orbit reduction used.
 
General separation harmonic formula from F constant response: L(r)=V^-1 Σ_AP c1 c2 sin p4 sin(r p4)/(ω(ω+B)²), C_h=48 L(r)²/V by same isotropic angular symmetry. Full raw neutral discrepancy βΔ=C_norm+C_h. Free symmetrized charged bilinear M0=3(det P_+−+det P_−+)/2 =3 P03² real at temporal separation. Thus protected ratio R=-ΣAA/(4 sym M) has β(1−R)=(C_norm+C_h)/(4M0), per-g² coefficient = β(1−R)/4 because β=4/g². This is a bare finite coupling coefficient, not physical normalization.
 
## Numerical results
|N|r|C_norm|C_harm|βΔ total|free M0|β(1−R)|coefficient per g²|harm fraction|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|4|1|0.000063343728711|0.0000031327828701|0.000066476511581|0.029643992401|0.00056062380771|0.00014015595193|4.7126%|
|4|2|0.000066469871320|0.0000040851860840|0.000070555057404|0.0043329643341|0.0040708307272|0.0010177076818|5.7901%|
|4|3|0.000063343728711|0.0000031327828701|0.000066476511581|0.029643992401|0.00056062380771|0.00014015595193|4.7126%|
|6|1|0.00010853878689|0.0000022586127044|0.00011079739959|0.028819923473|0.00096111809333|0.00024027952333|2.0385%|
|6|2|0.000088075964557|0.0000030479599918|0.000091123924549|0.0016161849046|0.014095528966|0.0035238822415|3.3449%|
|6|3|0.000065961983684|0.0000029810682471|0.000068943051931|0.00045908142825|0.037544021436|0.0093860053589|4.3240%|
|8|1|0.00011960915960|0.0000010241758264|0.00012063333543|0.028775020807|0.0010480733988|0.00026201834969|0.8490%|
|8|2|0.000090634064413|0.0000013896733891|0.000092023737802|0.0014598058306|0.015759585260|0.0039398963150|1.5101%|
|8|3|0.000045803793571|0.0000012215913589|0.000047025384930|0.00017475348817|0.067273885949|0.016818471487|2.5977%|
N4 r3 is AP mirror of r1 (outside shortest half-period separation); not an independent longer-distance limit. 
L(r) N4 [0.0040875634927241,0.004667725261247,0.0040875634927242], N6 [0.0078091320272884,0.0090716547431442,0.0089715574273198], N8 [0.0093486008144555,0.0108896952451546,0.0102099198146648]. All positive numerical checks. Free M0 values verified against determinants directly; imaginary roundoff ≤4e−18. 
 
## Separation/log scaling diagnostics (not continuum fitting)
At same lattice spacing hypothetical log physical r differs from log lattice separation by constant log a; we know only r=1,2,3, so no physical units inferred. For N6 slopes of β(1−R) vs log r over r1→2 and r2→3 roughly 0.01895 and 0.05783; N8 roughly 0.02122 and 0.12705. Substantial change, no credible single logarithmic law in these small volumes. The underlying C_norm changes moderately while free denominator M0 decays rapidly; ratio thus rises even without growing absolute Δ. At fixed r1 and r2 N6→8 ratio rises about9% and12% respectively; at r3 ~79% (r/N=.5 vs .375). Harmonic fraction drops with N at fixed r but grows with separation at each N. r^6 C_norm N6 [0.0001085388,0.0056368617,0.0480862861], N8 [0.0001196092,0.0058005801,0.0333909655]; no stable r^-6 scaling observed. Proper continuum test would require r→∞, r/N→0 and physical current/field matching, regulator comparison; no extrapolation warranted. 
 
## Standalone code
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
 seps=np.array([1,2,3]);B=3-np.sum(np.cos(ap),axis=-1);omega=np.sqrt(B*B+np.sum(np.sin(ap)**2,axis=1))
 H=ch@(B[:,None,None]*e4+1j*sum(np.sin(ap[:,m])[:,None,None]*gamma[m]for m in range(4)));S=H/omega[:,None,None]
 D=(e4+ch@S)/2;Di=np.linalg.inv(D);P=-(Di-e4)@Ci
 phases=np.exp(-1j*ap[:,3,None]*seps);phase=phases/V
 Pxy=np.einsum('pr,pij->rij',phase,P);q=Pxy[:,:2,2:];r=Pxy[:,2:,:2]
 M0=3*(np.linalg.det(q)+np.linalg.det(r))/2
 assert np.max(abs(M0.imag))<1e-10
 # Eigenspace invariance: spatial signed permutations preserve time separation; pseudovector norm is invariant.
 keys=Counter(tuple(sorted(min(int(x),N-int(x))for x in k[:3]))+(int(k[3]),) for k in coords)
 def bb(k0):
  kk=np.asarray(k0);k=2*np.pi*kk/N;shift=np.ravel_multi_index(((coords+kk)%N).T,shape)
  out=np.zeros((len(seps),4,4),complex)
  for m in range(4):
   H1=ch@((gamma[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(gamma[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2
   S1=(H1-S[shift]@H1@S)/(omega[shift]+omega)[:,None,None]
   R1=-Di[shift]@(ch@S1/2)@Di
   for s in range(4):
    out[:,s,m]=phase.T@(-np.trace(ch@gamma[s]@R1,axis1=1,axis2=2)/4)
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
 for key,count in keys.items():
  val,re,tr=contribution(key);norm+=count*val;reality=max(reality,re);trans=max(trans,tr)
  # direct check random signed/spatial permutation of every nonzero representative
  if count>1:
   k2=list(rng.permutation(key[:3]));k2=tuple(int(x if rng.integers(2)==0 else (-x)%N)for x in k2)+(key[3],)
   vv,rr,tt=contribution(k2);orbitcheck=max(orbitcheck,np.max(abs(vv-val)));reality=max(reality,rr);trans=max(trans,tt)
 norm*=192/V
 print("N",N,"reps",len(keys),"of",V,"reality",reality,"transverse",trans,"orbit covariance",orbitcheck,flush=True)
 L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*np.sin(ap[:,3,None])*np.sin(ap[:,3,None]*seps)/(omega*(omega+B)**2)[:,None],axis=0)
 harm=48*L*L/V
 ratio=(norm.real+harm)/(4*M0.real)
 print("seps",seps,"log r",np.log(seps),"P03",Pxy[:,0,3],"M0",M0,flush=True)
 print("normal",norm,"harm",harm,"L",L,"total",norm.real+harm,"ratio β(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
 print("norm/r^−6",norm.real*seps**6,"harm fraction",harm/(norm.real+harm),flush=True)

```
