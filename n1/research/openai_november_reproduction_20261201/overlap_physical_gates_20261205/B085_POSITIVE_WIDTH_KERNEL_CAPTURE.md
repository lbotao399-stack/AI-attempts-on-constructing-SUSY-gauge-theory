# B08.5: exact positive-width kernel capture and signed source
December 5, 2026. Original AP massless half-overlap branch (#325), same normalized physical gauge fiber and positive Gaussian blocking. This is not a changed Ward clock or a score claim.

Let D obey the original overlap, charge and γ₅ identities. P=QᵀQ is the actual orthogonal retained projection of rank r, commuting with charge and chirality; Aα=D+αP, α>0. Strip only the deterministic factor (1+α)^(r/2) from the oriented Majorana Pfaffian p(Aα), put u=α/(1+α). Any literal Gaussian factor is tracked separately and restored; no likelihood involving a gauge-dependent factor is canceled. Let P₀ be the orthogonal projector onto ker D, k its dimension, G=P P₀ P on ran P, W=P₀ P P₀ on ker D, and D_h the original restriction to (ker D)⊥. Let p_h be the positive high Pf in its inherited orientation, K_h=−i(D_h⁻¹−I_h).

If rank G<k then p(Aα)=0, since ker Aα=ker D∩ker P by GW accretivity. Otherwise W>0, and S=ran P∩(ker D)⊥ is the orthogonal complement of ran G inside ran P. Put K_S=Π_S K_h Π_S|_S. Then the exact Pf factorization is

  p̂(u)=p(Aα)/(1+α)^(r/2)
       = p_h sqrt(det W) u^(k/2) det(I_S+u² K_S²)^(1/4).

Proof via normality and determinant lemma: replace D with D+εI and use its positive accretive orientation. As ε→0, p(D+εI)=ε^(k/2)p_h(1+o(1)) for fixed D. The compressed inverse is ε⁻¹G+P(1−P₀+iK_h)P+O(ε), using the original GW circle on high. Schur in ran G gives the factor (α/ε)^k det(G|ran G) at the determinant level. On its orthogonal complement the real part of the compressed high inverse is I and its skew-Hermitian part is iK_S. The operator K_S anticommutes with induced γ₅, so determinant of its complex linear factor equals the nonnegative square root of det(I+u²K_S²). Nonzero singular values of the map P|ker D give the equality det(G|ran G)=det W. The positive orientation and continuity under ε→0 fix all signs. The same formula with empty kernel and det W=1 applies on invertible fields.

For x=log u, κ_j the real K_S eigenvalues with multiplicity, and a_j=u²κ_j², the conditional log slope s=k/2+(1/2)Σ a_j/(1+a_j) is in [0,r/2], and derivative c=Σ a_j/(1+a_j)^2≥0. The actual gauge-fiber log pressure obeys (log Ẑ)'=E_α s and (log Ẑ)''=E_α c+Var_α(s). Bounded s and c justify differentiation on any finite α interval with Ẑ>0; identically zero fields contribute zero. The same-history positive likelihood ratio for u₂≥u₁ is between 1 and (u₂/u₁)^(r/2). The normalized laws are at total variation distance at most tanh(r |log(u₂/u₁)|/8), by the elementary sharp range-ratio estimate. This globally useful shape statement does not produce a scale-uniform pressure bound when r increases.

Projection-aware high bound: (Π_S K_h Π_S)² ≤ Π_S K_h² Π_S. Sylvester determinant identity and column Gram Hadamard imply det(I+u²K_S²)≤∏_j(1+u² κ_(h,j)² ||Π_S φ_j||²) for any orthonormal high eigenbasis φ_j of K_h. This upper actually retains alignment with the same-history transported retained projection, unlike a spectral-only count.

## Original literal signed two-leg marks

On captured fields set B=P_(h0) W⁻¹ and A_h=D_h+αΠ_S. Exact projection geometry gives Π_S=P−PP₀W⁻¹P₀P (extended by zero), since the subtracted summand is the orthogonal projection onto P(ker D) inside ran P. Factoring Aα into unit lower triangular, diag(αW,A_h), and unit upper triangular gives for any two literal rows ℓ,r
  ℓ* Aα⁻¹ r = α⁻¹ ℓ₀* W⁻¹ r₀ + (ℓ_h−Bℓ₀)* A_h⁻¹ (r_h−Br₀).
The original C conversion, ordered signs, AP weights and both time legs multiply these identities exactly as in the original mark. This is the analytic width comparison on the same fine fields, not an identification of the changed α action with the microscopic physical α=0 Ward numerator.

B*B=W⁻¹−I from P²=P. Thus both terms lose at most 1/λ_min(W) when bounded by the original leg product times α⁻¹ or ||A_h⁻¹||. The eigenvalues of W occur in pairs by the original quaternionic charge symmetry on ker D, are in (0,1], and neighboring capture strata can have arbitrarily small ones. Nevertheless sqrt(det W) ≤ λ_min(W), so the EXACT Pf capture prefactor uniformly cancels the worst inverse capture-angle costs of both terms. In particular, if Zhat positivity is given, raw marks on a captured k-dimensional kernel are bounded before gauge integration by
  u^(k/2) p_h det(I+u²K_S²)^(1/4)
    · (α⁻¹+||A_h⁻¹||) ||ℓ|| ||r||.
The coefficient of α^(k/2−1) at fixed singular D is p_h sqrt(det W) times the signed kernel contraction ℓ₀*W⁻¹r₀ (taking its original real/sign conventions), with the transported high term contributing only O(α^(k/2)) pointwise. The prefactor is nonnegative but the signed low contraction still depends on the original electric/magnetic/spin source alignment and on the exact clock.

Uncaptured sectors cannot simply be divided by p(Aα). Write U=ker D∩ker P, d=dim U. Both Aα and its adjoint preserve U and its orthogonal complement; original charge symmetry makes d even. If d≥4, every raw two-source coefficient is zero by unsaturated Majorana slots. If d=2, only the exterior order-two projection of the original two source slots onto U survives, with the fixed Berezin orientation; its coefficient is exactly the complement's Pfaffian p(Aα|U⊥). The same kernel-capture proof applies there with kernel dimension k−2 and unchanged r, so this raw term is also O(α^(k/2−1)) at fixed field. The normalized p(Aα) law does not see these genuinely unsaturated zero-body strata, even while an unnormalized two-source coefficient can survive. For α=0 the A09 index and reality conditions force vanishing of original two-source coefficients at all nontrivial massless kernels, since k≥4.

An exact signed nonvanishing or a uniform bound at the physical cutoff still needs the original projected source covariance and the high inverse in the ambient law. These formulas establish neither. See separate modular verifier note, which checks the determinant factors rather than the scientific sign.


## Odd Ward reader under exact contact-restored width, and true p_D saturation

For invertible original D, set L=(1−uP)^(1/2), D_* = L Aα L = I−L(I−D)L, and S_0=D⁻¹−I=iK. The body Pf of D_* is exactly p̂(u), and elementary inverse multiplication yields
  D_*⁻¹−I = L S_0(I+uP S_0)⁻¹ L.
Use L⁻¹ in the added source transport on both literal original endpoints, and restore the exact local I contact (or keep it separately with its full mixed terms). This is an explicitly invertible width-comparator convention, not a claim that D_* equals the original width action or that the source differs at u=0. Ordering and original Ward clock weights are unchanged. The γ₅-odd part of the contact-stripped divided response with restored legs is exactly
  i [ K − u² K P K_P (I+u² K_P²)⁻¹ P K ],   K_P=PKP|ran P.
Proof: Woodbury gives S_0(I+uP S_0)⁻¹=iK+uKP(I+iuK_P)⁻¹PK. Expand the last inverse into (I−iuK_P)(I+u²K_P²)⁻¹ and retain terms odd under chirality. Each original literal ordered odd pairing error is bounded in absolute value by
  (|u|/2) ||PKℓ|| ||PKr||,
because u²|κ|/(1+u²κ²)≤|u|/2; on bounded original spectral caps it is O(u²). The formula is exactly even in u, but a negative u is only an algebraic continuation, not a second positive Gaussian width. The γ₅-even width complement has not been dropped from the full generating polynomial; it is removed only in this expressly odd reader. Singular raw sectors require the preceding no-division handling.

There is a physical normalization check for integrating the error against the actual original massless p_D (not the new p̂ law). Let J=C† followed by complex conjugation in the unitary, skew, original charge convention. From CD skew one gets DᵀC=CD, J²=−I, and J D J⁻¹=D†. Original overlap normality implies J preserves each complex λ eigenspace: D†Jφ=overline(λ)Jφ for Dφ=λφ, hence D Jφ=λ Jφ. Thus each such eigenspace has even dimension; γ₅ adds the distinct conjugate eigenspace when λ is non-real. The only real overlap-circle eigenvalues are 0 and 1. In particular the singular values 0<σ<1 lie in genuine quartets in the original massless D, irrespective of whether lifts of Aα have balanced near-zero pairs. The largest |K| equals sqrt(1−σ²)/σ at the smallest σ. Under the original mass polynomial D_m=m+(1−m)D, 0<m≤1, the two identical singular-pair Pf factors at σ are both replaced by sqrt(σ²+m²(1−σ²)). All other pairs are nondecreasing, and the common positive orientation is unchanged. Hence exactly
  p_D ||K||² ≤ m⁻² p(D_m).
This pays the two projected inverse legs in the original massless law. Combining with the actual pressure estimate E_m(ℰ/V)≤C/β and literal normalized Fourier clover maps ||J_A(p)||_HS²≤Cℰ/V gives a uniform-in-p estimate for the odd block comparison
  |E_0[marked_width_error(p)]| ≤ C |u| (Z_m/Z_0)/(m² β).
Use intact physical m=0 measure on the left, original β=4 log N, and auxiliary same-history m only as the upper-bound device. This does not control the measure change from p_D to p̂: latter can put mass on captured singular fields and one must retain separately the covariance of the old signed phase with the true ratio, as well as raw zero-body terms. Nor does this bound establish relative error at an unknown small signed macroscopic clock. The width identity cleanly isolates those remaining obstructions without modifying physical clock or formula.
