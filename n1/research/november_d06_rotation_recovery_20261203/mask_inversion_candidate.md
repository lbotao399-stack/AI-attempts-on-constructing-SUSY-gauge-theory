# Exact removal of the fine-collar active-anchor mask in the physical angular pairing

D06 Wilson–Majorana only, Issue #300 / PR #303, input `14cff7c154226b0d755d6399a4a3b4127a019de0`, human Renko6626; native Dot root derivation, distinct native Astra review. No Codex. This pays the collar-active omission that was **not** paid in R109 or the initial conditional K-score proposal. It does not bound the neutral force/quartic covariance that survives.

## 1. The actual fine source and deterministic eligible-anchor mask

Keep the original strict-subpole physical scalar source/calendar and positive compressed Gibbs approximation of R78 [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md) blob 69cec95f49d52927e6a12e564e7cd27e2de68d43, R96 [actual_sobolev_band.md](actual_sobolev_band.md) 5080c733f72bee26304f6e6da128f2bc74f3f0b2, signed contact/loop restoration. Write P=μ_r K for the **same** actual normalized first retained gauge kernels, and f_x=q_{r,x}−E_μr q_{r,x} for the literal compatible scalar additive mass mark (fine-only). Fine C(x,y)=E[f_x f_y]=C(y−x) has fine translations and proper hypercube symmetry; on the selected common mass or the centered per-mass averaged law max Ĉ≤Cβ^(1/3). The physical H3 angular pairing is a^-2 Σ_h C(h) ψ̄(ah), with already paid crossed-loop/contact error; ψ̄ smooth, proper-hypercube averaged, fourth-order vanishing at relative zero. No RP assumed for μ_r exactly.

Let b≫R, b≪N, R a fixed sufficiently large polynomial in β that exceeds complete reads of R78 action factors, R103 all affine force, full contracted quartic and score marks (not only positions of their anchors), and actual K reads/normalizers. Use a deterministic periodic rectangular partition into cells of sides comparable to b, with fine collar S of base links of thickness C R along cuts, so different interiors have no factor reading both, as in [collar_information_candidate.md](collar_information_candidate.md) 15a41bb16f22ed069628c157e6009e1b554a98ec. Let m_x∈{0,1} mark anchors whose full differentiated bonds, padded data reads and site score belong to one interior plus S, with all differentiated bonds active. Enlarge the excluded collar width by a fixed multiple of R if needed to ensure all these conditions. Thus m is deterministic and p=V^-1Σ_x m_x≥1−C R/b via slab counting (irregular comparable periodic cell sizes allowed; no divisibility beyond the actual kernel calendar). In particular p→1 at any b=a^-1/2 β^-L, fixed L, on the original compatible calendar. This is only geometric density, not a physical small-error argument.

For a covariance matrix H on fine anchors, let Ħ(h) be its average over simultaneous fine translations and all proper-hypercube transformations of the two indices (with a fixed reference origin). This averaging is a convex average of unitary permutation conjugations, producing a translation-convolution matrix with proper hypercube symmetries, preserving Loewner inequalities, operator norm bounds, and bounded supports up to fixed norm equivalence constants. It requires no fine one-step translation equivariance of the actual coarse K. It is a symmetrization of results at *one actual* K/grid, not changing the dynamics. For deterministic diagonal M with diagonal m, exact fine scalar symmetry gives
```
  overline(M C M)(h)=w(h) C(h),
  w(h)= (1/|G|) Σ_{g∈G} m_{g0}m_{gh},                         (1)
```
where G is the finite semidirect group of translations and proper-hypercube permutations on the fine torus. No approximation w≈1 is used below.

## 2. An exact bounded inverse in the finite Fourier Wiener algebra

Use normalized Fourier for functions, ŷ(k)=V^-1 Σ_h e^(−2πi k·h/N) w(h), so w(h)=Σ_k e^(2πi k·h/N) ŷ(k); for covariance operator eigenvalues use **unnormalized** Ĉ(k)=Σ_h e^(−2πi k·h/N) C(h). The normalized Wiener norm ||g||_W=Σ_k |ĝ(k)| obeys ||g t||_W≤||g||_W||t||_W by convolution and triangle, independent of V and all mask irregularities. Autocorrelation (first average translations, then rotations) yields
```
  ŵ(k)≥0,    ŵ(0)=p²,    Σ_k ŵ(k)=w(0)=p.
```
Indeed translation averaging of m produces |m̂(k)|², then finite hypercube index permutations average without changing the zero coefficient. Since m takes 0/1, w(0)=p. In particular w(h)≥2p−1 by the union bound for the two active events; positivity also follows from Fourier triangle.

If p>1/2,
```
   w=p²+r,  ||r||_W=p−p² < p²,
   w^(-1)=p^(-2) Σ_{n≥0}(−r/p²)^n,
   ||w^(-1)||_W ≤ 1/[p(2p−1)] .                                (2)
```
This absolutely convergent geometric series is the exact pointwise inverse at every displacement, even those crossing the cuts of an irregular grid. At p≥9/10 the bound is <2. Unlike an estimate by the fraction of omitted anchors, (1)–(2) permit a genuine all-anchor identity for the original H3 at every cutoff. There is no differentiability requirement on the autocorrelation mask.

Suppose L(h) is a translation-averaged covariance or cross-covariance kernel with support d(h,0)≤C b and unnormalized Fourier sup ≤Q_β (possibly signed, complex, non-PSD). On that support insert a smooth radial cutoff χ(h/(C'b)), equal one and compactly supported within a constant multiple of b. The actual near test estimate R61 [near_angular_window.md](near_angular_window.md) 42dd68ec970da91dcce4d638c9515416465b43cd gives normalized Wiener norm ≤C_F (ab)^4 for χ ψ̄(ah). No separate derivative estimate for ψ̄/w is needed: the same finite Fourier product inequality gives
```
  |a^-2 Σ_h L(h) ψ̄(ah)/w(h)|
    ≤ a^-2 Q_β ||χ ψ̄(ah)/w||_W
    ≤ C_F a² b⁴ Q_β /[p(2p−1)].                                 (3)
```
For polyβ Q_β choose b=a^-1/2 β^-L₀ with sufficiently large fixed L₀, still b≫R and b≪N, then (3) tends to zero. Superpolynomial uniform pointwise errors after division are still superpolynomial because w≥2p−1 and V, a^-1 are at most exponential in β. Thus we can remove the deleted collar-active *pair availability* exactly while paying every local term using only its Fourier price. We do not estimate difference of the unnormalized angular pairings with/without a mask by its deleted fraction.

## 3. Actual applications to the full force/quartic collar representation

Use R103 [edge_casimir_force_candidate.md](edge_casimir_force_candidate.md) eb8f3aef85af1363610908d9365fc2a56f869625, Eq(1)–(2); define direction-summed b_x,D_x,S_x, A=m_sea+4, with both incident edges per direction averaged at x, D including the **entire** contracted j²+k (normalized second affine jet, not square alone). On every real field 2 b_e=−S_e−D_e. The same-law good-field source equation gives A q_x−6=Σν b_νx+e_x with ||e_x||₂=sp uniformly, as R103 (do not assert pointwise equality on rare bad fields). Center e_x and all marks. Let H=E_P[·|S,V], where V is the actual full first retained field. Because K is normalized,
```
 T_e=Σ_j j_ej X_j log K(V|U),   2H b_e=−H D_e+H T_e
```
for active differentiated edges only. It is the conditional Ward after integrating *the actual* held K and all genuine gauge variables, with the derivative of the true U-dependent normalizer included. This is audited in the new separate K-score packet. Let T_x matching direction sum, E T_x=0; define
```
 f^H_x=m_x H f_x,    D^H_x=m_x H(D_x−E D_x),    T^H_x=m_x H T_x .
  2 A f^H_x=−D^H_x+T^H_x+e'_x,  sup_x ||e'_x||₂=sp .              (4)
```
Only eligible anchors appear; at other anchors multiply by zero. The compressed covariance norm of the masked raw q vector is bounded by max Ĉ (diagonal multiplication M is a contraction), and H is an orthogonal projection, hence Cov(f^H) inherits that bound. The raw T vector has finite fixed kernel-read support covariance and polyβ operator norm by E[T|U]=0 and independence of genuine distinct K factors given U; multiplying M and projecting cannot increase it. D^H has polyβ operator norm by (4), treating the residual matrix by the trace bound Σ||e'_x||²=sp even with V price. No positivity of D or physical transfer gap is assumed.

R109 exact conditional cell independence with full V means the masked prior covariance satisfies
```
  M C M = Cov(f^H) + P', 
  P'=E Cov(m f | S,V),
```
with P' PSD and cell-local (support d≤Cb), operator norm ≤max Ĉ. The conditional T increment is centered given S, and for eligible x its complete T read plus local K factors are in the cell+S. Given S, all cell histories/observations factor under the true P. Thus cross covariance of T^H_x with D^H_y or f^H_y, and with T^H_y, vanishes for different interior assignments, including the possibly nonzero S-only means of D^H_y. The K-score packet proves the corresponding exact statement with all native signs and marks; here we use only the positive covariance. Cauchy–Schwarz on linear combinations bounds cross operator norm by sqrt of the two covariance norms. In particular all of
```
  L=P'+(4 A²)^(-1)[Cov(T^H)−Cov(D^H,T^H)−Cov(T^H,D^H)]
```
have local support and polyβ Fourier sup after group averaging, so from (1),(4)
```
  w(h) C(h) = (4 A²)^(-1) overline Cov(D^H)(h) + overline L(h) + sp.
```
It follows that the **unmasked original physical H3** equals
```
  (4 A²)^(-1) a^-2 Σ_h [overline Cov(D^H)(h)/w(h)] ψ̄(ah)
       + O_F(a² b⁴ polyβ + a²β⁸)+sp.                               (5)
```
Here all pair observations are taken from the same grid/collar and true history, and the inverse weights are exactly the probability that the two anchors were eligible under the uniform group symmetrization. The previously omitted collar-active field values are not declared small or discarded. All local K-score cross terms have been eliminated after **exact group-averaged pair-availability inversion**. The fine-only collar version without V follows directly with T=0, H=E[·|S], same mask mechanism and paid local conditional covariance. The covariance quotient on the right need not be PSD (we never infer a new PSD source after dividing); all positivity/Fourier estimates used on local error kernels are before division. For mass averaging work in the centered per-mass direct integral; w and geometry independent of mass, A factor may be left inside the mass integral. The coefficient 4 A² is neither a new finite-spacing physical normalization nor a tuned trajectory.

The remaining **actual full neutral D** conditional mean covariance in (5), tested by ψ̄/w, must still be estimated on physical separations, not only individual site variance. Since w is positive ≤1 and ≥2p−1, a pointwise absolute physical far decay supplier would transfer with the same exponent; a delicate signed annular angular cancellation for a smooth test cannot automatically be transferred to the oscillatory inverse-mask weight. The latter needs its own analysis, e.g. estimate the actual weighted kernel or control aliases; (3) only pays compact local pieces. This new exact mask removal therefore does not imply the neutral physical middle band, full D06, or mass-tuned graded D10. No score/G change.

## 4. Validation

Finite exact Fourier/conditional projection controls and strict Lean helpers accompany this note. They check the arithmetic, mask autocorrelation and Fourier inversion bookkeeping, not the full analytic measure or R103 proof. Independent source/analytic review required before publication.
