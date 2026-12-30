# Original S quartic exchange: leading Gaussian order, block geometry and finite correlated evaluation

Independent /root/947_breaking_scope, Dec27 UTC. Pins: December8 double_current_legendre_contacts_dec08.md b7e0a3ef6ad909ba5007fa9b676501a9a087f98a §§3–4; Marked identity 42e7bd87deb31f5a72dc61563e70c0e81b69614a; original uv20_exact_blocking.md f1c9be16f985bef85869c7c86f04981537aa3ca4 §§1,3 proves unique actual monotone nested root transport, Q_b coefficient b^-2, noise −c_b C^-1; Matching #949 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1 (1); Joint a6eabf5dfdace4684494449f516d7c7c81bdc2af (1), Family 5f0685ba0bccbb970885783c60819db6a08d3579 §1 physical measured rows. Earlier literal orbit test np-E13-original-S-quartic-orbit-exchange-dec27.md includes source sign and exact quartic contraction. Scope strictly a formal finite weak expansion about identity on toron-deleted fixed Gaussian, no actual full gauge weak asymptotic, no grade or continuum claim.

## 1. Leading order, exact physical row scale

Take links U_e=exp(i g σ·A_e/2) at fixed finite lattice, toron-free Gaussian transverse A with covariance (curlᵀcurl)^+ per color. Here g is canonical bare coupling. Same-root L_b=g-dependent b^-1/2 Q_b; affine noise is −c_b C^-1 independent of links at one root. P=−D^-1 C^-1 (raw field-order). Expand S_raw= g S1+g² S2+..., B_i=U_i P L_b^T, A_block=L_b P L_b^T−c_bC^-1. Then B_raw^0=0, B_raw^1=S1 P0 L0^T. A^0 is color scalar, so epsilon projection kills every B^k A^0 term, identically each gauge direction. A^1=L1 P0 L0^T+ L0 P1 L0^T+ L0 P0 L1^T. The first possible raw cubic tensor is g² times Π_ε(B_raw^1 ∧ A^1). Covariance makes A^1 vanish on an infinitesimal pure gauge (root conjugation commutes with A^0); B1 vanishes since F1 vanishes. Thus transverse gauge fixing suffices for this coefficient. Vacuum/Pfaffian and higher gauge-action perturbations multiply identically zero lower tensors, so do not enter leading Gaussian expectation. This statement is formal expansion with torons excluded, NOT true full finite-regulator beta-first asymptotic, which can contain toron contributions.

Actual FE normalized current has microscopic singleton C^i_{7/2}v_i per a⁴f from Matching(1). Extract exact Z_i,N=g_bare a^{7/2} C^i_{7/2}v_i, so row is a^{1/2} f (F_lattice/g_bare) with spin-plane coefficients Z_i,N. This is identity of powers, not uniform bound on Z. Hold Z fixed in formal coefficient. For this row B_norm begins degree0 with F1, but Π(B0 A0)=0 pointwise; cubic starts order g and quartic exchange at order g². For original S without /g, quartic starts g⁴. At special 2^4 clover F1 vanishes at every p (spatial-temporal all p∈{0,π}; clover Fourier curl includes cos(p_mu/2) cos(p_nu/2)), so raw cubic can start g³, exchange g⁶. Do not infer generic g³ from that finite probe.

## 2. Geometry upper bound on integrated leading coefficient

At fixed b, volume side N>=32b, AP spin and periodic transverse Gaussian with constant toron mode deleted, denote G_b(x)=(P0 L0^T)(x), where L0=b^-5/2 over b^4 sites. Use free lattice symbol bounds |P0(x,y)|≤C(1+|x-y|)^−3 plus periodic tail O(N^-3), |Cov(A)(x,y)|≤C(1+dist)^−2, |Cov(F1,A)(x,y)|≤C(1+dist)^−3. These follow smooth-symbol dyadic bounds with AP low mesh and zero deleted periodic mode; clover is finite lattice derivative. Equivalently required kernel hypotheses for the estimate. Uniform constants do not depend on b,N in this range. Free derivative sign requires unit spectral gap of H0, so D1 linear in link generator has exponentially localized ends about differentiated link; P1=−D0^-1 D1 P0. Thus G_b smeared by such bounded exponential kernel has same estimates:
near block (distance to root≤Cb), |G_b|≤C b^-3/2; far |G_b(x)|≤C b^{3/2}r^-3, with finite periodic image tail. Proof: sum |P0| over b^4 cell sites ≤Cb near box, multiply b^-5/2; far sum direct. Hence sum|G_b|²≤Cb by splitting dyadic shells. For B_norm leading field-strength row B0=a^1/2 Σ f F1 G_b Z, free clover covariance operator bounded (curl covariance projection). RMS ≤C sqrt(ab)∥f∥∞|Z|=C sqrt(u)∥f∥∞|Z|.

For bulk contribution A1_bulk=L0 P1 L0^T, its kernel coefficient to a localized A(z) is bounded by H_b(z)=C b^-3 near box, C b³r^-6 far, after exponential smoothing. Green convolution C_g*H is O(b^-1) on radius O(b), O(b r^-2) outside (split source near root, near z, remaining shells). Then Σ H_b(C_g*H_b)≤C: near sum b^4*b^-3*b^-1; far shells factor b^4 Σ R^-4. Consequently RMS A1_bulk≤C, and |E B0 A1_bulk|≤C sqrt(u)∥f∥∞|Z|.

Path term A1_path: L1 row at x is b^-5/2 times sum of generators along actual hierarchical monotone path, length≤4(b−1) by donor composition. Each endpoint weight in A1_path is bounded by L0(x)|G_b(x)|≤Cb^-4, total O(1). RMS of a path linear form ≤C sqrt(b) by |Cov A_e,A_f|≤C/(1+distance)^2, monotone path separates steps by Manhattan length, sum over step differences finite. This absolute estimate alone is not uniform. But **integrated leading correlated coefficient** uses clover–A covariance, not independence:
sup_e |Cov(B0,A_e)|≤C sqrt(a)∥f∥∞|Z| Σ_y |G_b(y)|(1+dist(y,e))^-3 ≤ C sqrt(a) b^-1/2 ∥f∥∞|Z|.
The convolution bound follows dyadic inner box b^−3/2 × O(b) and far shells b^1.5 R^-3R^-3 with 4D volume. If e far, split y near e, near root, and remaining; maximum bounded by same b^-1/2, including AP finite-image tails. Summing at most Cb edges per endpoint and O(1) weights gives
|E(B0 A1_path)| ≤ C sqrt(u)∥f∥∞ |Z|.
No assumption on independence of curvature and path is used, and this is not an absolute norm estimate of full path holonomy.

Thus conditional formal Gaussian cubic coefficient with unscaled χ_b is bounded C g sqrt(u)∥f∥∞|Z|, both bulk and path. At fixed u, leading term small if g|Z| small, not established for actual fitted Z or interacting residual. Marked measured row is u^{5/2} χ_b: triple source coefficient scales u^{15/2}, hence bound C g u^8∥f∥∞|Z|. Rescaled body Hessian u^5 K, φ'=u^{5/2}φ; exchange quartic coefficient in φ' scales u^-10 from unscaled φ, so bound C g² u^-9∥f_1∥∞∥f_2∥∞|Z_1 Z_2| if unscaled inverse body norm bounded as donor states. This is not an assertion for u→0. All constants may depend on finite fixed physical domain/profile and specified root. For raw S insert extra g each mark.

Crucially g√b need not small on continuum trajectory; higher path orders and rough holonomies do not obey this fixed-order expansion uniformly. Need actual complete four-row L1/variation estimate at level N (saturated minors) including source normalization and mixed measured/auxiliary weights; no transfer from this computation.

## 3. Actual deterministic finite Gaussian contraction

Literal pilot pilot_overlap_gauge_neutral_v2.py SHA256 6a7211d72446b89c64fe84aed0508801bd96141ca633ac9979d33f8840cd9e23. Shape 2³×4, all AP, b=1 raw χ, g coupling as above. Analytic sign Frechet first derivative uses divided difference (sign e_i−sign e_j)/(e_i−e_j) only across sign subspaces. For F1 linear clover map, gauge Gaussian average T2 exactly by replacing A direction inside P1 with Cov F1_p for each plane,color. No Monte Carlo. Local mark same root T2≤1.91e−18 numerical zero, consistent full inversion (F even, P1 centered offdiagonal chirality odd, same-point rooted P1). Shift mark y=e4 (root x=0) gives T2 max0.000853728650111398, and quartic raw g⁴ coefficient at S rows8,0 and φ slots0,1,6,7 is −1.093278912031545e−6 +2.1056e−22i. At y=2e4 T2≤4.27e−20, numerical zero. Thus generic separated physical source geometry has nonzero leading Gaussian coefficient, not just one orbit. Actual full measure with torons, normalization Z and fixed width b→∞ not addressed. Floating arithmetic finite check, no certified interval.

Independent directional non-special check: shape 2³×4, seed13 Gaussian link generators iσA (parameter t twice canonical g for same A), b=1, y=0, before Gaussian averaging; analytic R1 max1.8913657438019398, Π(B1 A0)≤5.64e−16, T2 max0.2523959413349875. Nonlinear even average [T(t)+T(−t)]/(2t²) at t=1e−4,2e−4,4e−4 gives 0.252395954070383,0.252395992276678,0.2523961451012262; max error6.45e−8,2.58e−7,1.03e−6, consistent O(t²). This verifies derivative formula but not averaged value.

Reproduce exact Gaussian contraction (run with PYTHONDONTWRITEBYTECODE=1 python - --shape 2,2,2,4; pilot reads command argument):
```python
import sys
sys.path.insert(0,'.')
import pilot_overlap_gauge_neutral_v2 as m
import numpy as np,itertools
V,N,ix=m.V,m.N,m.idx
curl=np.zeros((6*V,4*V))
for y in m.sites:
 for pi,(mu,nu) in enumerate(m.planes):
  n=6*ix[y]+pi
  curl[n,4*ix[y]+mu]+=1;curl[n,4*ix[m.nb(y,mu)]+nu]+=1
  curl[n,4*ix[m.nb(y,nu)]+mu]-=1;curl[n,4*ix[y]+nu]-=1
Cov=np.linalg.pinv(curl.T@curl,hermitian=True,rcond=1e-12)
I0=m.eye; H0=3*I0.copy()
for mu in range(4):
 fw=(m.G[mu]-np.eye(4))/2;bw=(-m.G[mu]-np.eye(4))/2
 for y in m.sites:
  i=12*ix[y];k=12*ix[m.nb(y,mu)];sg=-1 if y[mu]==m.SHAPE[mu]-1 else 1
  H0[i:i+12,k:k+12]+=sg*np.kron(fw,np.eye(3))
  H0[k:k+12,i:i+12]+=sg*np.kron(bw,np.eye(3))
e,V0=np.linalg.eigh(m.Ch@H0);s=np.sign(e);mask=s[:,None]!=s[None,:]
fac=np.zeros((N,N));fac[mask]=(s[:,None]-s[None,:])[mask]/(e[:,None]-e[None,:])[mask]
D0=(I0+m.Ch@V0@np.diag(s)@V0.conj().T)/2
I=np.linalg.inv(D0);P0=-I@m.Ci
eps=np.zeros((3,3,3))
for p in itertools.permutations(range(3)):
 eps[p]=(-1)**sum(p[i]>p[k] for i in range(3) for k in range(i+1,3))
def proj(B,A):
 B=B.reshape(16,4,3);A=A.reshape(4,3,4,3)
 return (np.einsum('abc,isa,tbuc->istu',eps,B,A)-np.einsum('abc,itb,sauc->istu',eps,B,A)+np.einsum('abc,iuc,satb->istu',eps,B,A))/6
def frow(y0,mu,nu):
 F=np.zeros(4*V)
 for path in [[(mu,1),(nu,1),(mu,-1),(nu,-1)],[(nu,1),(mu,-1),(nu,-1),(mu,1)],[(mu,-1),(nu,-1),(mu,1),(nu,1)],[(nu,-1),(mu,1),(nu,1),(mu,-1)]]:
  y=y0
  for d,z in path:
   w=m.nb(y,d,z);F[4*ix[y if z==1 else w]+d]-=z*.25;y=w
 return F
def dprop(a,color):
 gen=1j*m.S[color]/2
 adj=np.array([[np.trace(m.S[c]@(gen@m.S[d]-m.S[d]@gen)).real/2 for d in range(3)]for c in range(3)])
 H1=np.zeros((N,N),complex)
 for mu in range(4):
  fw=(m.G[mu]-np.eye(4))/2;bw=(-m.G[mu]-np.eye(4))/2
  for y in m.sites:
   i=12*ix[y];k=12*ix[m.nb(y,mu)];sg=-1 if y[mu]==m.SHAPE[mu]-1 else 1
   R=a[4*ix[y]+mu]*adj
   H1[i:i+12,k:k+12]+=sg*np.kron(fw,R)
   H1[k:k+12,i:i+12]+=sg*np.kron(bw,R.T)
 D1=m.Ch@V0@(fac*(V0.conj().T@m.Ch@H1@V0))@V0.conj().T/2
 return I@D1@I@m.Ci
j=slice(0,12)
for y0 in [(0,0,0,0),(0,0,0,1),(0,0,0,2)]:
 T=np.zeros((16,4,4,4),complex)
 for rho,sigma in m.planes:
  a=Cov@frow(y0,rho,sigma)
  if np.max(abs(a))<1e-14:continue
  for color in range(3):
   P1=dprop(a,color);R=np.zeros((16,N),complex)
   for mu in range(4):
    S=m.G[rho]@m.G[sigma]@m.G[mu]
    for spin in range(4):R[4*mu:4*mu+4,12*ix[y0]+3*spin+color]=S[:,spin]
   T+=proj(R@P0[:,j],P1[j,j])
 K=-np.kron(np.einsum('aibi->ab',P0[j,j].reshape(4,3,4,3))/3,np.eye(3))
 L=np.linalg.inv(K)
 T3=np.einsum('labc,ijk->laibjck',T,eps).reshape(16,12,12,12)
 pairs=list(itertools.combinations(range(12),2));quad=list(itertools.combinations(range(12),4));row={k:i for i,k in enumerate(pairs)}
 M=np.einsum('sjab,ac,bd->sjcd',T3,L,L)
 M=np.stack([M[:,:,a,b] for a,b in pairs],axis=-1)
 E=np.einsum('iar,ab,jbs->ijrs',M,L,M)
 Y=np.zeros((16,16,len(quad)),complex)
 for ji,z in enumerate(quad):
  for u in itertools.combinations(range(4),2):
   a=tuple(z[i] for i in u);b=tuple(z[i] for i in range(4) if i not in u)
   Y[:,:,ji]+=(-1)**sum(x>y for x in a for y in b)*E[:,:,row[a],row[b]]
 ind=np.unravel_index(np.argmax(abs(Y)),Y.shape)
 print(y0,'T2',np.max(abs(T)), 'exchange',ind[:2],quad[ind[2]],Y[ind])
```

E13 remains HOLD, no claim of actual nonperturbative Q-action coefficient.