# Uniform AP Green transfer from isotropic N=20 or N=24 and a kernel-safe relative test

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

This extends the actual support-weighted transfer calculation of 01:42. The rational compact defect, orientation, support and true Wilson AP seam are unchanged. The reference itself still needs a verified sign or gap. These bounds are relative to the proven native free Wilson gap at mass \(M=1\).

## Executed all-cutoff bounds

For each reference \(R=20,24\), use the earlier explicit direct Taylor/DFT code to compute the true weighted free Green coefficient differences for all integer targets \(36\le N\le42\). For \(N\ge42\) dominate the target difference by the measured \(R\)-to-42 per-displacement bound plus the exact signed-image absolute bound for 42 versus all larger volumes. The latter uses the already verified infinite-volume coefficient bound \(4\cdot 2^{-\|x\|_\infty}\), so we add eight times the first 80 images at N=42, and \(10^{-14}\) for all farther images. The coefficientwise maximum of these seven **upper** envelopes is a single symmetric positive scalar majorant working for every N≥36. Comparison is in the common exact weighted defect support \(D_w\); all potential sites are included and \(\max w_x<7.732\).

The same explicit algebraic/error envelope as in 01:42 applies; the longest complex direct dot length is now 42 instead of 36, which is still far within the conservative \(2\cdot10^{-10}\) free-kernel component budget, once augmented by the stated upward operations. The tail uses exact powers of two via ldexp. The weighted positive row estimate uses a stored dyadic positive vector, and its upward round-off allowance is unchanged.

| Isotropic reference | Uniform positive-row bound at iteration 0 | At iteration 9 | Rounded transfer norm bound | Sufficient actual reference gap |
|---|---:|---:|---:|---:|
| 20 | 0.0029987579023 | 0.0017144804911 | <0.00172 | >0.014 |
| 24 | 0.0001895162448 | 0.00009784019112 | <0.000100 | >0.0008 |

Indeed \(1/(1+7.732/0.014)>0.00180\) and \(1/(1+7.732/0.0008)>0.0001034\), both larger than the respective bound. Thus either reference, if its original unshifted signed inertia and physical gap are certified, gives the identical native overlap index on **every** admitted padded isotropic \(N\ge36\). This applies whichever index is actually certified; no signed result is imputed to either new reference.

## Relative certificate with exact zero defect modes

Let \(W\) be an isometric embedding of the fixed defect-space frame and write the Hermitian defect on that space as \(B=XJX\), \(X=|B|^{1/2}\), \(J^*=J,\ J^2=I\), choosing \(+1\) on zero modes. Define \(G=W^\dagger H_0^{-1}W\), \(F=J+X G X\). The two Schur complements of the Hermitian border \(\left(\begin{smallmatrix}H_0&WX\\XW^\dagger&-J\end{smallmatrix}\right)\) give
\[
 n_-(H_0+WBW^\dagger)-n_-(H_0)=n_+(F)-n_+(J).
\]
Because J is invertible even where X vanishes, exact zero defect modes do not require deletion. Their relative contribution cancels. When F is gapped,
\[
 H^{-1}=H_0^{-1}-H_0^{-1}WX F^{-1}XW^\dagger H_0^{-1},
 \qquad
 g_H\ge\frac{g_F}{g_F+\|B\|}.
\]
This follows from the literal free gap one and contains no inverse of B or small-defect-eigenvalue amplification. For reference 24, a relative gap \(g_F>.00620\) suffices at exact \(B\), with \(\|B\|\le7.732\). Allowing a conservative \(10^{-5}\) physical input/repair perturbation outside the surrogate, use \(g_F>.0065\) for comfortable margin.

For verification, define an exactly Hermitian surrogate in an exactly repaired orthonormal eigenbasis, with exact dyadic nonnegative roots \(x_i\) and literal diagonal signs \(j_i=\pm1\); take the surrogate eigenvalues to be the exact products \(j_ix_i^2\). Bound **difference in the physical \(B\)** by eigensolver residual, polar repair and root-square products. Do not assert a perturbation bound on \(J=\operatorname{sign}B\) across a zero, or Lipschitz continuity of the square root there. Build the approximate F with the exact surrogate and the enclosed true free G, then bound the sign at a strictly positive relative gap and only afterward compare the full exact physical H by additive perturbation.

One useful variant needs no operator norm of an indefinite triangular-factor inverse: suppose two exactly reconstructed Hermitian factors \(F_\pm\) satisfy \(\|F_\pm-(F\pm sI)\|\le\eta<s\). If both verified positive inertias are equal, then the common count is the positive inertia of F and all actual eigenvalues have absolute value at least \(s-\eta\), by Loewner comparison. This can certify the needed modest relative gap without interval inversion of B. The algebra and numerical threshold were independently audited; no actual reference certificate is asserted here.

## Minimal replay

Use the direct DFT and weights definitions in the 01:42 all-cutoff note. Replace its main block from ref=int onward by the following block, and run it separately with argument 20 and 24.

```python
from itertools import product
X,w=weights()
dd=tuple(2*(X.max(0)-X.min(0))+1); middle=np.array(dd)//2
pts=np.indices(dd).reshape(4,-1)-middle[:,None]
ref=int(sys.argv[1]) if len(sys.argv)>1 else 24
kmin=36;kmax=42
gref=inverse(ref,pts)
tail=np.zeros(pts.shape[1])
for j in product((-1,0,1),repeat=4):
 if any(j):
  dr=pts+kmax*np.array(j)[:,None]
  tail+=np.ldexp(1.,-np.max(np.abs(dr),axis=0))
tail=8*tail+1e-14
a=np.zeros(pts.shape[1])
for N in range(kmin,kmax+1):
 v=inverse(N,pts)-gref
 h=abs(v[0])+np.sqrt((v[1:]**2).sum(0))+6*2e-10+1e-12
 if N==kmax: h+=tail
 a=np.maximum(a,h)
 print('envelope after target',N,'max',max(a),flush=True)
a*=1+1e-11
st=np.array([dd[1]*dd[2]*dd[3],dd[2]*dd[3],dd[3],1]); key=X@st; k0=middle@st
def mv(z):
 q=w*z
 y=np.empty(len(w))
 for j in range(0,len(w),64):
  y[j:j+64]=w[j:j+64]*(a[key[j:j+64,None]-key[None,:]+k0]@q)
 return y
z=np.ones(len(w))
for j in range(10):
 y=mv(z)
 print('reference',ref,'positive uniform row bound',j,max(y/z)*(1+1e-8),'seconds',time.time()-T0,flush=True)
 z=y/np.mean(y)
```
