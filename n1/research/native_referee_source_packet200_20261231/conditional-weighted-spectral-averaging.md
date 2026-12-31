# Sufficient actual collective transport/spectral averaging source for physical near-mass weighted cells

A conditional exact receiver identifying what a genuine collective signed Ward/likelihood and spectral transversality must supply. Not an asserted actual affine gauge deformation, not a generic monotonicity claim for ΓD. Uses same original positive sea m=aρ and fixed old positive F_I.

## 1. Dimension-free affine Hermitian averaging

For finite Hermitian H(t)=H0+t A with A≥a_* I>0, any interval J and fixed f,
 ∫_{R} <f,E_J(H(t))f> dt ≤ |J|/a_* ||f||².
Proof: z=x+iε, ε>0, factor
 A^1/2 (H(t)−z)^−1 A^1/2 = (t I + A^-1/2 H0 A^-1/2 − z A^-1)^−1.
For fixed g, the imaginary part of its quadratic resolvent is nonnegative (original Hermitian resolvent congruence). Integrate t over real line; all poles of t-resolvent lie strictly in upper half-plane because −z A^-1 has strictly negative imaginary part, and on lower half semicircle resolvent = t^-1 I+O(t^-2). Cauchy contour gives imaginary integral π||g||². Equivalently each scalar diagonal resolvent integral has that value. Integrate x over interval J enlarged by vanishing epsilon, Stone formula and Fatou give
 ∫ <g,A^1/2 E_J(H(t)) A^1/2 g> dt ≤ |J| ||g||².
Choose g=A^-1/2 f; norm²≤||f||²/a_*. Any bounded t interval only decreases positive integral. For semidefinite A can retain weighted formulation on range via A+δI regularization and spectral interval enlargement, if actual f admits controlled A^-1/2 range norm. This is exact affine spectral averaging independent of matrix dimension, no union over eigenvalues. Arbitrary nonlinear/indefinite collective gauge derivative does NOT satisfy this theorem merely because some compressed matrix element is nonzero.

## 2. Exact old-weighted actual transport needed

Let ν_I(dU,dω)=F_I(U,ω) π_m(dU,dω), true original gauge and normalized auxiliary history law, finite mass E_m F_I≤C. A collective parameter family Φ_t acting on ACTUAL bare+auxiliary history with true same-law comparison would suffice if, for a fixed parameter interval of order-one length with bounded reference density,
 ν_I ≤ C ∫ (Φ_t)_* ν_I dt
 as positive measures on relevant histories (or same inequality for actual fixed projected row reads with a separately paid error). This is a one-sided averaged domination, weaker than uniform likelihood ratios. It is stronger/different than unweighted π_m comparison because old F_I may depend on history and can be unbounded. Equivalently prove the direct weighted conditional pushforward inequality with true old source in base integrand, not change mass or use independent marginals.

Assume on base histories, after actual unitary transport of native H_D=ΓD and physical row, the path yields affine comparison H0+tA as in §1 with a_*≥c a on required row range, and actual literal fixed f_t pulls to one f with ||f||²≤C a E_N² (or a genuinely controlled error squared o(aρ)). Set Q=E_{|H_D|≤Cm} (strictly positive native subset only smaller). Then parameter averaging gives
 E_m F_I ||fQ||² ≤ C a E_N² ρ · E_m F_I + paid errors
because |J|=2Cm and m/a=ρ. The same for g under the SAME ν_I. This is the exact sufficient weighted observed low energy scale; no requirement to bound all near-mass rank or every vector Gram.

For original once-fixed old K_I rank completion, independent native heights c,d∈U obey
 Σ |f E_c K_I E_d g|≤C_I/m ||fQ||||Qg||
by native diagonal and rank-update SVD orthogonal CS. On near-mass band physical fractional weight≤Cρ^p. Weighted Cauchy under ν_I then gives E_m F_I Σ weighted cells≤C E_N² ρ^p, vanishes for every fixed p>0 (wave E_N subpower). No independence between observed rows or old F_I. More generally spectral averaging gain ρ^b on both row squared norms suffices iff b>1−p. If only one endpoint gain, b/2>1−p required. Thus an actual linear spectral averaging source is exactly adequate for full frozen fractional near-mass positive bound.

## 3. Approximate affine comparison quantitative tolerance

For actual transported Hermitian H'(t) differing from comparison H(t) in operator norm ≤δ, and inner J=[−Cm,Cm], enlarged J_L=[−Cm−L,Cm+L], spectral projection leakage ||E_{J_L^c}(H) E_J(H')||≤C δ/L. Proof split complement above/below, use Sylvester equation for cross projection: restriction H on one side and H' on inner have separated ordered spectra gap L, solve inverse X↦H_out X−X H'_in by convergent semigroup integral with norm≤1/L. Right hand projection(H−H')≤δ. Thus for any fixed transported f,
 ||E_J(H')f||²≤2||E_{J_L}(H)f||²+C (δ/L)²||f||².
After parameter averaging, row gain relative to a is bound
 C[(m+L)/a +(δ/L)²].
Choose L/a∼(δ/a)^{2/3} if δ≪a, yielding C[ρ+(δ/a)^{2/3}]. To pay fractional p with two endpoints, this sufficient approximate criterion requires δ/a=o(ρ^{(3/2)(1−p)}) (strict exponent margin; wave factors accounted), unless a sharper comparison or monotone averaging theorem supplied. In particular merely polynomial physical effective error a N^-c is insufficient against inverseρ.

Actual B7 collective derivative theorem gives compressed leading a Γγ b current +O(aB sqrtη) on diffuse low subspaces, with η polynomial, and existence of current direction may be adaptive/indefinite. That is a derivative criterion, not positivity, affine spectral averaging, or likelihood domination. Exact gauge-orbit Ward [χ,H_D] annihilates equal signed eigenspace and cannot shift spectrum. Need genuine transverse collective current projection and same old-weighted likelihood after physical coarse-to-fine transport, or alternative nonmonotone spectral averaging with explicit row measure. No actual donor of these conditions claimed here.
