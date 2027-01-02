# Gauge invariant curvature-based stability of the tuned auxiliary heat operator

This improves the smooth globally trivial chart comparison: no comparison to flat links or global gauge trivialization is needed for a finite operator lower bound. It uses the exact original Paper/Step02 covariant Wilson regulator and the previously proved additive finite heat RP mass. The bound is in actual plaquette adjoint sup δ, not a physical mass gap or a claim for the interacting normalized law.

Let δ=max_{x,i≠j}||Adj U_p−I||≤1/60. All norms below are operator norms on the original finite all-AP spin/color Hilbert space. Constants independent of N and T. T_i are the actual directional covariant unitary hoppings, including original cut. For i≠j and any orientations ±, T_i^±T_j^± vs T_j^±T_i^± differ by multiplication with the appropriately oriented translated plaquette, followed by the same unitary shift. The AP signs cancel because the two paths cross the same two directional seams, independently. Inverse or conjugated plaquette has the same norm defect δ. Thus ||[T_i^±,T_j^±]||≤δ. In the same direction the powers commute exactly.

Put K_i=I−(T_i+T_i†)/2, S_i=(T_i−T_i†)/(2i), K=ΣK_i, A=iΣγ_i S_i. Then 0≤K_i≤2I, ||K||≤8, ||S_i||≤1, A†=−A, and S_i²=2K_i−K_i² exactly because the two operators are functions of the same unitary. All cross-direction commutators between K_i,S_j are O(δ). Original W=−I+K+A and H=ΓW give

  X=H²−I = W†W−I
          = K²−Σ_i K_i² + E,
  E = [K,A] + Σ_{i<j} γ_iγ_j [S_i,S_j].

Derivation: W†W=(K−I)²−A²+[K,A], use Clifford anticommutation and exact same-direction S_i². E is self-adjoint and ||E||≤Cδ, with original finite four-axis sum. Thus ||[K_i,H]||≤Cδ (K_i commutes with Γ), ||[A,H²]||≤Cδ (main polynomial K²−ΣK_i² is spin-scalar, commutators of each K_i with A are Oδ and E has small norm).

We first need a regulator band lower bound close to 1, not just the existing uniform regular band. For positive bounded P,Q and ||[P,Q]||≤Cδ, the elementary positive-root commutator estimate gives ||[P^{1/2},Q]||≤C'√δ. Proof: replace P by P+ε, use integral
  sqrt(P+ε)= (1/π) ∫₀∞ (P+ε)(P+ε+t)^−1 t^{−1/2} dt
in the commutator (the integral of the commutator converges), yielding ||[sqrt(P+ε),Q]||≤(1/2)ε^−1/2||[P,Q]||. Also ||sqrt(P+ε)−sqrt P||≤√ε by functional calculus on P, hence the total commutator is bounded by 2||Q||√ε+O(δ/√ε). Set ε=δ if δ>0, zero case exact. Then
  PQ+QP = 2P^{1/2} Q P^{1/2}+[P^{1/2},[P^{1/2},Q]]
          ≥ −C√δ I.
Apply to K_i,K_j. Thus H²≥(1−C√δ)I, and for sufficiently small δ, L=(H²)^−1/2 satisfies
  G^−1 I≤L≤(1+C√δ)I,
with fixed uniform G from the bounded Wilson hopping. On all actual Regular fields the original H band g≤|H|≤G is separately available; restrict δ small where the extra lower estimate is used. This is solely a UV regulator estimate.

## Actual overlap dissipative form controls K up to sqrt δ

The exact overlap D=(I+Γ sign H)/2=(I+W L)/2 gives
  2 Re D=I−L+(K L+L K)/2+(A L−L A)/2.
Analytic finite functional calculus on a fixed complex neighborhood of the positive regulator band gives ||[K_i,L]||+||[K_i,L^{1/2}]||+||[A,L]||≤Cδ by contour resolvent commutator identity. Here [K_i,H²] follows from [K_i,H]. No dimension factor. Consequently sym(KL)=L^{1/2} K L^{1/2}+O(δ), by the double commutator identity. To compare this to K itself, use the positive-root commutator estimate with P=K, Q=L^{1/2}: ||[K^{1/2},L^{1/2}]||≤C√δ. Writing the two positive products using K^{1/2}L^{1/2} and the reversed order shows
  L^{1/2} K L^{1/2}=K^{1/2} L K^{1/2}+O(√δ)
  ≥G^−1 K−C√δ I.
(The difference of products is bounded by fixed bounded factors times the commutator.) Including I−L and A L−L A gives
  Re D ≥ c K − C√δ I.
Independently, U=Γ sign H is unitary and D=(I+U)/2 implies exact ReD=D†D≥0. This is a form estimate, not an inverse.

## Uniform lower bound for real tuned finite heat

Write r=1−tanh T and m_T=r/2. The exact earlier identity is
  D_T−m_T=(1−r)D+R_T,
  R_T=(1/2)U g_T(H²) X,
  g_T(z)=[tanh(T√z)−tanh T]/(z−1)
with removable value at 1. On a fixed positive-band contour surrounding both [g²,G²] and 1 and staying a fixed distance from 1 at its boundary, principal √ gives Re√z≥c0>0. Therefore |g_T(z)|≤C exp(−c T) for a fixed c>0 and T≥1. Cauchy integral gives both ||U g_T(H²)||≤Ce^−cT and ||[K_i,U g_T(H²)]||≤C δ e^−cT. For the latter use [K_i,H]≤Cδ and fixed two-band contour for sign H (Γ commutes with K_i), then the positive contour for g_T(H²). Again these are noncommuting operator estimates, not a scalar derivative extrapolation.

For B_T=U g_T(H²), any ψ, and F either K or K_i:
  <ψ,B_T F² ψ> = <F B_T† ψ,Fψ>
                = <B_T† Fψ,Fψ> + <[F,B_T†]ψ,Fψ>.
Take absolute values. Since F²≤8F and F≤K, norm bounded factors give
  |<ψ,B_T F²ψ>|≤C e^−cT (<ψ,Kψ>+δ||ψ||²).
Also |<ψ,B_T Eψ>|≤C δ e^−cT||ψ||². Sum the actual X=K²−ΣK_i²+E decomposition, not a false |X|≤CK assumption on noncommuting matrices. Thus
  |<ψ,R_Tψ>|≤C e^−cT (<ψ,Kψ>+δ||ψ||²).
Using the dissipative overlap bound controls K by ReD+√δ I, and obtains the actual uniform finite form estimate
  Re(D_T−m_T) ≥ (tanh T−C e^−cT) Re D − C e^−cT √δ I.
Since ReD≥0, for T sufficiently large the parenthesized factor is nonnegative, so
  Re(D_T−m_T) ≥ − C e^−cT √δ I.

No independent gauge measure, no gauge chart, no flat-connection comparison, and no gap for D. The exact all-AP hopping is retained.

As an immediate stable-resolvent corollary, take actual lattice spacing a and a fixed positive continuum TEST mass ρ. On any sequence with e^−cT √δ=o(a), the finite inverse norm of D_T−m_T+aρ is ≤2/(aρ); D+aρ ≤1/(aρ) always. In particular smooth non-flat gauge background has δ=O(a²), so stability holds for any T→∞, not only T≫log(1/a), even if there is no globally small raw-link chart. Smooth sampled spinor consistency uses original link parallel transport and local covariant Taylor (previous note) in each smooth local chart; global spin section, including actual seam and transition functions, is identical. Therefore the fixed-positive-test-mass continuum Green comparison is available on any fixed smooth bundle with a matching actual discrete realization and such local charts, not just a trivial fixed global gauge. It does NOT supply a uniform physical massless inverse.

This is stronger than the global smooth trivialization argument and can be used on genuine rough fields IF the displayed gauge-invariant rate is verified. The original deep microscopic selected auxiliary heat T=o(log(1/a)) and mere fixed-collar/weak plaquettes do not automatically satisfy that rate, so no interacting selected limit or full Step05 follows. The true fitted real auxiliary mass and normalized physical gauge pressure still require their actual full source/trajectory. No native replay or score.
