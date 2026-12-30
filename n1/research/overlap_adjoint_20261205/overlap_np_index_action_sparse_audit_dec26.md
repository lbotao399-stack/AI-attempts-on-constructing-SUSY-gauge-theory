# Direct lattice index–action independent audit and sparse checks (December 26)

Read-only independent same-family review of overlap_np_index_four_minimal_kernel_dec26.md §§7–9. Pinned donor yang-mills-group/OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0, fetched YM/CF/Operator/Gap.lean, YM/CF/Lattice/Cliff.lean, YM/CF/Lattice/Overlap.lean. Actual route measure_and_chiral.md and gauge_weight.md at b62ef8e5 confirm full closed support e≤1/60 and literal half-overlap. No score/repo edits.

## Exact audit

Donor lap=1−(T+T*)/2, diff=(T−T*)/2, inc=lap+gamma diff; H0=−1+sum inc, H=chir H0; H²=H0*H0 exactly. gamma Hermitian, gamma_mu²=1, distinct gamma anticommute, chir=gamma1 gamma2 gamma3 gamma4. Expanding (B−1−K)(B−1+K) gives L and V exactly as §7:
 L=(B−1)^2−sum A_mu²,
 V=sum gamma_mu[B,A_mu]−sum_{mu<nu}gamma_mu gamma_nu[A_mu,A_nu].
Partial spin trace of V zero. Trace of H R0 and H R0 V R0 has chir times <4 gamma, zero without commuting site coefficients. Resolvent R=R0−R0VR0+R0VR0VR exact nonsymmetric order. Index for literal half-overlap is −Tr sign H/2 (trace chir and nonzero GW-paired sectors cancel); magnitude insensitive to convention for chirality orientation. Cycle final R to front, RH commute; Schatten trace bound ||RH|| ||R0||² ||V||_HS². §9 integral at a=b=.5 correct: with t=a x, split at x=1, first integral x=tan²θ gives 1/2+3π/16, second half-integral gives ln2/2−1/4, multiply a^-2=4 yields 1+3π/4+2ln2.

For signed commutators [T_mu^±,T_nu^±], unitary multiplication/conjugation proves same HS norm b; four distinct net shifts modulo periods≥3 imply exact disjoint matrix supports. Thus ||[A_mu,A_nu]||²=b²/4 and ||[C_mu,A_nu]||²=b²/4; different n≠mu terms of [B,A_mu] likewise disjoint. Clifford HS orthogonality gives ||V||²=4[(1/2)+(1/4)]sum b²=3sum b². SO3 rotation defect exactly (e,e,0) singular values, so b²=2 sum_p e_p². Flat AP signs cancel on plaquette and don't alter displacement supports. Fundamental f=||1−U||, e≤2f, S=sum f²/2, so ||V||²≤48S. Exact sharper formula e²=8 S_p−4 S_p² per SU2 plaquette (S_p=1−cos(theta/2)), but not a stronger uniform multiplicative constant. For period2 only rank2 improvement, not signed displacement orthogonality. Nonzero index lower action follows in actual collar but says nothing about entropy/pre-factors as N and beta grow together.

§8 tower mixed Pfaffian argument: rank-one selection proof is valid, quaternionic eigenbasis holds for each compressed nonnegative real source; Moore determinant coefficient multi-affine in rank-one decomposition by polynomial Pfaffian degree d. No new audit of UCP/index compactness prerequisites requested. §6 prior accepted those. Do not confuse positivity of charged sector products with neutral observable or nonzero continuum limit.

## Sharper direct bound from scalar L gap

Donor Gap.lean lap_diff_sq gives lap_mu²−diff_mu²=2lap_mu. Hence
 L=1+sum_{mu<nu}(lap_mu lap_nu+lap_nu lap_mu).
The donor lap_pair_err lemma bounds this pair's difference from (1−T_mu)^* lap_nu (1−T_mu) by 2e in operator norm; latter positive. Thus each pair ≥−2e I and L≥1−12e≥4/5 on actual full collar. Meanwhile H²≥1/2 from donor gap. This strengthens §9 R0 norm independently of H. Use a=.5,b=.8:
 I(a,b)=∫ t^-1/2 sup_{u≥a} sqrt(u)/(u+t) * (b+t)^-2 dt
       =2∫₀¹ du/[(1+u²)(b+a u²)^2] + (1/2)(b^-2 log((a+b)/a)−1/[b(a+b)]).
Numerical quadrature I=2.1603577798537077, 24 I/π=16.50391773651601. Rigorous conservative bound I<221/100 via 100-term LEFT Riemann sum of decreasing positive first integrand (all rational), log(13/5)<1 (e>13/5), and exact Fraction comparison. Then π>3.14 gives 24 I/π<17. Hence periods≥3 admit |ν|<17 S uniformly, stronger than <37 without new hypotheses. This uses actual donor lemma, not measured eigenvalues.

Equivalent rational verification:
```python
from fractions import Fraction as F
a,b=F(1,2),F(4,5)
I1=sum(2/(1+F(i,100)**2)/(b+a*F(i,100)**2)**2 for i in range(100))/100
I2=(1/b**2-1/(b*(a+b)))/2
assert I1+I2<F(221,100)
assert 24*(I1+I2)/F(314,100)<17
```

## Actual sparse matrix check

Use explicit donor gamma convention, adjoint SO(3) rotations via Rotation.from_rotvec; fundamental near-identity lift implicit positive cos. Counting Hilbert norm. All axes AP signs at seam of T, actual SO3 plaquette matrices computed from link products. N=3 is algebra test (odd volume not physical Pf orientation); N=4 satisfies regulator even condition. No topological sample required for these identities. Dense R0 only on site-color (not spin) used for actual blockwise traces. Reproducible stdin command:

```bash
OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python3 -I -B - <<'PY'
import numpy as np, scipy.sparse as sp
from scipy.spatial.transform import Rotation
from scipy.linalg import solve
from scipy.sparse.linalg import eigsh
from itertools import combinations,product
g=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],dtype=complex)
chir=np.diag([1,1,-1,-1])
pairs=list(combinations(range(4),2))
def comm(x,y):return x@y-y@x
def hs(x):return float(np.sqrt(np.sum(np.abs(x.data)**2)))
def maxabs(x):return float(np.max(np.abs(x.data),initial=0))
def run(N,seed):
 rng=np.random.default_rng(seed); n=N**4; dim=3*n; coords=np.array(list(product(range(N),repeat=4))); ix=np.arange(n)
 idx=lambda p:np.ravel_multi_index(tuple(p.T),(N,)*4)
 neigh=[]; R=Rotation.from_rotvec(rng.normal(scale=.0015,size=(4*n,3))).as_matrix().reshape(4,n,3,3)
 T=[]
 for m in range(4):
  q=coords.copy(); q[:,m]=(q[:,m]+1)%N; j=idx(q); neigh.append(j)
  sign=np.where(coords[:,m]==N-1,-1,1)
  rows=(3*ix[:,None,None]+np.arange(3)[None,:,None]+np.zeros((1,1,3),int)).ravel()
  cols=(3*j[:,None,None]+np.arange(3)[None,None,:]+np.zeros((1,3,1),int)).ravel()
  T.append(sp.coo_matrix(((R[m]*sign[:,None,None]).ravel(),(rows,cols)),shape=(dim,dim)).tocsr())
 I=sp.eye(dim,format='csr'); C=[(t+t.T)*.5 for t in T]; A=[(t-t.T)*.5 for t in T]; B=sum(I-c for c in C)
 K=sum(sp.kron(g[m],A[m],format='csr') for m in range(4))
 H0=sp.kron(np.eye(4),B-I,format='csr')+K; H=sp.kron(chir,I,format='csr')@H0
 L=(B-I)@(B-I)-sum(a@a for a in A); V=sum(sp.kron(g[m],comm(B,A[m]),format='csr') for m in range(4))-sum(sp.kron(g[m]@g[k],comm(A[m],A[k]),format='csr') for m,k in pairs)
 err=H@H-sp.kron(np.eye(4),L,format='csr')-V
 bv=np.array([hs(comm(T[m],T[k]))**2 for m,k in pairs])
 ca=np.array([hs(comm(C[m],A[k]))**2 for m,k in pairs])
 aa=np.array([hs(comm(A[m],A[k]))**2 for m,k in pairs])
 bnorm=sum(hs(comm(B,a))**2 for a in A)
 shift_orth=[]
 for m,k in pairs:
  vals=[comm(T[m] if i==1 else T[m].T,T[k] if j==1 else T[k].T) for i,j in product([-1,1],repeat=2)]
  shift_orth.extend(abs(v.multiply(w.conjugate()).sum()) for v,w in combinations(vals,2))
 plaq=np.array([R[m]@R[k,neigh[m]]@np.swapaxes(R[m,neigh[k]],1,2)@np.swapaxes(R[k],1,2) for m,k in pairs])
 sv=np.linalg.svd(np.eye(3)[None,None]-plaq,compute_uv=False)
 e=sv[:,:,0]
 W=np.sum(1-np.sqrt(np.clip((np.trace(plaq,axis1=-2,axis2=-1)+1)/4,0,1)))
 R0=solve((L+.7*I).toarray(),np.eye(dim),assume_a='pos')
 tr0=0j; tr1=0j
 # Direct blockwise cyclic trace, avoids dense spin-site matrix
 for i,j in product(range(4),repeat=2):
  Hij=H[i*dim:(i+1)*dim,j*dim:(j+1)*dim].tocsr()
  if i==j: tr0+=Hij.multiply(R0.T).sum()
  if Hij.nnz:
   Vji=V[j*dim:(j+1)*dim,i*dim:(i+1)*dim].tocsr()
   if Vji.nnz:
    RH=R0@(Hij@R0);tr1+=Vji.multiply(RH.T).sum()
 print(dict(N=N,seed=seed,nsite=n,H2_hs=hs(err),H2_max=maxabs(err),H_herm=hs(H-H.getH()),AA_rel=np.max(abs(4*aa-bv))/max(bv),CA_rel=np.max(abs(4*ca-bv))/max(bv),BA_rel=abs(bnorm-.5*sum(bv))/sum(bv),V_rel=abs(hs(V)**2-3*sum(bv))/sum(bv),HS_displacement=max(shift_orth),rank2_max=np.max(np.maximum(abs(sv[:,:,1]-e),sv[:,:,2])),plaquette_HS_rel=np.max(abs(bv-2*np.sum(e**2,axis=1)))/max(bv),e_max=e.max(),V2_over_S=hs(V)**2/W,trace_HR0=abs(tr0),trace_linear=abs(tr1)))
for N in [3,4]:
 run(N,1729+N)
PY
```

Executed output:
N=3 seed1732 nsite81, H² error HS 9.841898835532642e−14, max1.0658141036401503e−14, Hermitian0; AA_rel=CA_rel=3.08861373771078e−16, BA_rel=0, V_rel=4.995299549935475e−16, HS_displacement=0, rank2_max=4.681174533387988e−16, plaquette_HS_rel=1.1119009455758809e−14, emax=.011534429497274555, V²/S=47.999863326543434, trace_HR0=trace_linear=0.
N=4 seed1733 nsite256, H² error HS1.7771343069181335e−13, max1.4210854715202004e−14, Hermitian0; AA_rel=CA_rel=2.312055743536833e−16, BA_rel=0, V_rel=6.631703054631589e−16, HS_displacement=0, rank2_max=4.95997905023046e−16, plaquette_HS_rel=1.3525526099690476e−14, emax=.012821250275544444, V²/S=47.99986234895292, trace_HR0=trace_linear=0.

Both emax≤1/60. So finite measured checks use actual sparse shifted matrices, not random dense surrogates. The exact spin-displacement identities are algebraic and the measured small residuals merely verify implementation. No direct numerical estimate of nonzero-index sector fugacity or actual interacting integral.

Verdict: conditional ACCEPT §§7,9 with actual donor gap and orientation; sharpen to <17 S above. §8 quaternionic mixed determinant algebra ACCEPT under exact minimal kernel and UCP inputs as stated. Same-family scientific audit only.

## Further sharpening using donor pair expectation: <13 S

The donor proof of lap_pair_err actually writes the pair anticommutator as Q_i^* B_j Q_i + X + X*, where Q_i=1−T_i, X=(1/2)Q_i^*[Q_i,B_j], and ||[Q_i,B_j]||≤e. Thus on a normalized v the expectation is ≥−e ||Q_i v|| (not merely ≥−2e). Interchange i,j and average. With b=<B> and sum_i||Q_i v||²=2b, sum over 6 pairs proves <L>≥1−(3e/2)sum_i||Q_i v||≥1−3e sqrt(2b). Also L≥(B−I)² (since −A_mu²≥0), hence <L>≥(b−1)². If b≥2 the latter ≥1; if b≤2 the former ≥1−6e. On e≤1/60, L≥9/10. The exact V decomposition has ||V||≤18e: 12 off-diagonal [B,A_mu] terms each ≤e (expand C_nu,A_mu using donor shift_switch) and 6 [A_mu,A_nu] terms each ≤e. Therefore H²=L+V≥1−24e≥3/5. This does not assume smoothness or improve collar.

Set a=3/5,b=9/10 in I(a,b) above. Numerical I=1.6726217975380173, constant 24I/π=12.777889296068487. Strict rational <13 proof:
```python
from fractions import Fraction as F
from math import factorial
a,b,N=F(3,5),F(9,10),100
assert sum(F(23,25)**k/factorial(k) for k in range(5))>F(5,2)
# Hence log(5/2)<23/25 by exp monotonicity.
I1=sum(2/(1+F(i,N)**2)/(b+a*F(i,N)**2)**2 for i in range(N))/N
I2=(F(23,25)/b**2-1/(b*(a+b)))/2
assert 24*(I1+I2)/F(314,100)<13
```
The first integral is strictly below decreasing-integrand left sum, and π>3.14. Thus for periods≥3, actual full collar |ν|≤cS with c<13 (strict for S>0), improving 37 and 17, with the same HS constant 48. On periods2 analogous bound uses original nonorthogonal displacement factor, not 48. This is an exact operator bound, not a numerical estimate of the action minimum.