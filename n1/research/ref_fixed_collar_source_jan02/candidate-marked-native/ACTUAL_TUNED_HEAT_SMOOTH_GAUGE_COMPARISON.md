# Additive heat mass tuning on non-flat smooth gauge backgrounds

This extends the previous free diagnostic to genuinely noncommuting smooth gauge connections, on the same literal overlap kernel. Scope: classical fixed-background continuum convergence, with a fixed positive TEST mass when comparing inverse operators; NOT the interacting selected gauge measure or a physical mass gap. Both kernels use the same all-AP seam and same actual gauge links. No change of finite physical cutoff law.

## Exact original kernels and uniform regular spectral band

Paper/Step02 has W=-I+K+A, with
  K=Σ_i [I-(T_i+T_i†)/2],   A=Σ_i γ_i(T_i−T_i†)/2,
where T_i is the actual adjoint covariant hopping with fixed all-AP cut. Therefore K†=K, A†=−A, H=ΓW is Hermitian and H²=W†W. Write D=(I+Γ sign H)/2, D_T=(I+Γ tanh TH)/2. Original regularity bounds give a common physical finite Wilson regulator band g≤|H|≤G with g>0 independent of side, not a physical spectral gap of D. This holds for all sufficiently fine smooth gauge links because their plaquette curvature is O(a²). The real auxiliary shift is m_T=(1−tanh T)/2 as in the exact previous finite heat RP source, with the full scalar unchanged.

Let a=1/N (fixed physical torus side in these units). For a smooth periodic SU2 connection A on the trivial bundle, use the original fundamental parallel transports on length-a links and their adjoint representation. This is the actual Wilson gauge link, not a globally commuting approximation. Let ψ be a smooth spin/color section with the original AP lift in all directions, and use the normalized lattice ℓ² norm a⁴ Σ_x ||ψ_x||². Covariant first-order Taylor along each link, also across the seam using the AP extension, gives
  (T_i ψ_a)_x = ψ(x)+a∇_i ψ(x)+O(a²),
  (T_i† ψ_a)_x = ψ(x)−a∇_i ψ(x)+O(a²),
with uniform remainder from actual second covariant derivatives on compact domain. Therefore
  W ψ_a=−ψ_a+a D_cont ψ_a+O(a²),
  W† ψ_a=−ψ_a−a D_cont ψ_a+O(a²),
where D_cont=Σγ_i∇_i acts on the original adjoint representation. The same is true with the smooth section D_cont ψ in place of ψ. Applying W† to the first identity using its uniform bounded operator norm gives the cancellation
  (H²−I)ψ_a=O(a²).
No norm inverse of D is used; smooth links need not commute.

On the original positive band H²≥g²I, the continuous divided difference [(s^-1/2)-1]/(s−1) is bounded uniformly (extend at s=1). Thus
  D ψ_a=(I+W)ψ_a/2+O(a²)=a D_cont ψ_a/2+O(a²).
This also shows the literal factor half in this overlap normalization.

## Exact tuned heat difference on actual non-flat smooth test

Put r=1−tanh T. Functional calculus gives exact identity
  D_T−m_T I=(1−r)D + R_T(H),
  R_T(H)=Γ sign(H)[tanh(T|H|)−tanh T]/2.
Indeed Γ sign H=2D−I; substitute and cancel the constant r/2. Equivalently, R_T=Γ sign H f_T(H²)/2 with f_T(s)=tanh(T√s)−tanh T and f_T(1)=0. For T≥1,
  sup_{s∈[min(g²,1),max(G²,1)]}|f_T'(s)|
  ≤ C T exp(−2T min(g,1)).
Factor f_T(H²)=g_T(H²)(H²−I) via the actual continuous divided difference g_T. The preceding smooth test bound therefore gives
  ||R_T(H) ψ_a|| ≤ Cψ a² T exp(−2T min(g,1)).
Thus with T→∞ at ANY rate, including actual T=o(log N),
  a^-1 (D_T−m_T)ψ_a → D_cont ψ/2
on each smooth AP section of this genuine non-flat classical family. The raw engineering normalization and actual additive mass remove the free residual obstruction without relying on a physical inverse. This statement alone is not convergence of inverse on arbitrary sections.

## Stable fixed-positive-test-mass inverses without an interacting gap

For the same smoothly trivialized gauge connection we can also show the normalized resolvent comparison. Let H_0 be the true all-AP flat Wilson kernel at the SAME side. Fundamental link parallel transports differ from 1 by O(a) in this fixed global chart, so ||H−H_0||≤C_A a by the actual nearest-neighbor row/column norm (including seam). Define
  E_T(H):=Γ[tanh(T H)−sign(H)]/2−m_T I,
so D_T−m_T = D+E_T(H). On the common regulator band use two fixed disjoint complex contour rectangles around [g,G] and [−G,−g], entirely in Re z≥g/2 and ≤−g/2 respectively, at distance δ>0 from each spectrum. The function tanh(Tz)−sign(real component) is holomorphic in both rectangles, uniformly ≤C exp(−gT) on each contour for T≥1 (use 2e^{-2Tz}/(1+e^{-2Tz}) and its negative counterpart). The resolvent identity under Cauchy integral then gives
  ||E_T(H)−E_T(H_0)||≤C exp(−gT)||H−H_0||.
This is a genuine operator-norm estimate for noncommuting H and H_0, uniform matrix dimension; scalar f' bounds alone would not suffice for this noncommuting comparison.

To obtain stability, use the exact flat Fourier eigenblocks only for the comparison connection:
  D=(I+(b+iγs)/λ)/2, D_T−m_T=(tanh T+(b+iγs)tanh(Tλ)/λ)/2,
  b=−1+Σ(1−cos p_i), λ²=b²+Σ sin² p_i≥1.
We need a lower bound of the REAL part of E_T(H_0), not solely of D_T−m_T, because D(H) is not equal to D(H_0). On each flat block,
  Re E_T(H_0)=−r/2−(b/2λ)(1−tanh(Tλ))
             =−r Re D(H_0)+(b/2λ)[r−(1−tanh(Tλ))].
This second term is negative when b<0, so it is NOT valid simply to claim E_T(H_0)≥−r Dsign†Dsign with positive remainder. Instead use the exact flat multiplier
  Re R_T(H_0) = (b/2λ)[tanh(Tλ)−tanh T].
For b≥0 it is nonnegative. For b<0, a direct bound λ²−1=2Σ_{i<j} (1−cos p_i)(1−cos p_j) gives λ−1≤C(1+b/λ)², since in this sector b is bounded and Σ(1−cos p_i)<1. More explicitly write v=Σ(1−cos), b=v−1, λ≥1; 1+b/λ≥v since b<0. Also λ²−1≤v². Hence λ−1≤v²/2≤(1+b/λ)²/2≤(1+b/λ)/2. The scalar mean value across λ≥1 yields
  Re R_T(H_0) ≥ −C T e^{-2T} Re D(H_0),
and consequently Re E_T(H_0)≥−e_T Re D(H_0), with e_T=r+C T e^{-2T}→0. This uses actual λ identity, valid on ALL AP momenta including modes near the other edges of Brillouin zone.

For every regular H, Γ sign H is unitary, so Re D(H)=D(H)†D(H)≥0. The same fixed-contour resolvent identity for sign gives ||D(H)−D(H_0)||≤C a. Hence the displayed flat lower bound transfers:
  Re(D_T(H)−m_T)≥(1−e_T) Re D(H)−C a(e_T+e^{-gT})I
                 ≥−a ε_T I, ε_T→0.
Take fixed positive continuum TEST mass ρ>0. Then D_T−m_T+aρ and D+aρ are invertible with norm bounds
  ||(D_T−m_T+aρ)^-1||≤2/(aρ),   ||(D+aρ)^-1||≤1/(aρ)
for T large. This uses accretivity and finite square matrices, not a claimed physical gap of D or massless interacting theory. In the continuum D_cont is antihermitian on AP torus, so ρ+D_cont/2 is invertible with bounded inverse and smooth solution for smooth forcing (standard elliptic regularity on smooth compact bundle). For smooth f put ψ=(ρ+D_cont/2)^-1 f; the consistency identities already proved imply
  ||(a^-1(D_T−m_T)+ρ) ψ_a−f_a||_a→0
and likewise for a^-1D+ρ. Apply stable finite inverses to this residual. Both normalized lattice resolvents applied to f_a converge strongly in normalized lattice norm to ψ_a. In particular smeared two-point Green kernels on these fixed smooth NON-FLAT backgrounds agree in the limit, with this fixed positive test mass, and one can subsequently examine ρ→0 in any specified invertible continuum sector. No uniform massless inverse assumed or established.

This does not control arbitrary rough plaquette-small fields: the global chart O(a) and smooth test Taylor bounds are genuine fixed-background assumptions. Nor does it compare the two normalized gauge-integrated measures, even for gauge-only observables, since their Pfaffian/pressure factors still change with field. The full finite heat physical normalization and actual real interacting relevant mass fit remain required. Source-level theorem and independent finite matrix check; no native replay or score.
