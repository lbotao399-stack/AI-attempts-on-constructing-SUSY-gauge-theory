# B08.5: source-specific physical terminal exit on flat holonomies; global-cap probability obstruction
December 5, 2026. Original deterministic b-block, b=N/M with fixed finite terminal side M, true AP spin, native overlap. This is an actual source-specific favorable comparator plus a rigorous statement why its global gauge cap cannot directly control the ambient original body measure. No score claim.

## Exact native flat Fourier exit with uniform charge holonomy
Let D be the original half-overlap, P=Q_b†Q_b, A=D+αP, α≈1/b; let S=A⁻¹. On any genuine commuting flat toron, diagonalize the original constant adjoint holonomy in color and retain its actual shifted AP phases. In each coarse Fourier sector write covariant coarse k in its principal 4D Brillouin interval. Fine aliases are p_j=(k+2πj)/b, indexed by b choices per coordinate in their principal interval. The actual normalized rooted phase sum supplies `a_j= b^-4 Σ_{r∈[0,b)^4} exp(i p_j·r)`, up to harmless unitary root phases; w_j=|a_j|², Σw_j=1. The factorization into four geometric sums gives
 |a_j|≤C ∏_(μ=1)^4(1+|j_μ|)^-1
when aliases centered consistently. The free-symbol overlap has ||D^-1(p)||≤C/|hat p| for p≠0 with its unique zero at covariant p=0. Thus the NONCENTRAL part obeys the uniform absolute polynomial summability
 Σ_(j≠0)|a_j| ||D^-1(p_j)|| ≤ Cb Σ_(j≠0) [(1+max|j_μ|)∏_μ(1+|j_μ|)]^-1 ≤C'b,
because shells of max index r give O(r^-2 log³r). The central alias has ||D^-1(p_0)||≤Cb/|k| if k small, with actual pole −2i b γ·k/|k|² in its contact-stripped part.

Use the exact identity on nonsingular fine D, continued by the uniformly invertible P pivot through flat holonomy resonances:
 S Q† = D^-1 Q† [I+α QD^-1Q†]^-1.
The actual compressed contact `QD^-1Q†=I+T_k` has skew-Hermitian T_k. At small k its central weighted Clifford singular value is ≳b/|k| with w_0≥c>0, and the operator norm of the noncentral skew tail is O(b) (weights sum one). Thus the last bracket inverse is O(|k|) uniformly at sufficiently small k, since α≈1/b, and at general k it is at most 1 by accretivity. This cancels the potential central pole in the actual S Q†, even when the covariant charge holonomy approaches exact AP cancellation. The ordered gauge-covariant phase maps do not mix the independent color/scalar coefficients. For each plane-wave coarse source the pointwise original fine amplitude therefore satisfies
  |(S Q†ν)(x)| ≤ C b V^-1/2 ||ν||,
with the same bound for S† by γ5. Since fixed M gives only finitely many normalized coarse Fourier and spin-color sectors, Cauchy in their sum gives this bound for every coarse ν with a fixed C_M. No projection onto a special charged momentum is left in this statement.

## Exact site-fraction source bound for the true reentry comparison
Let E be ANY site-supported orthogonal projection (e.g. the original small support clipped geometry), s_E=#support(E)/V. Let T=(A+ηE)^-1, η≈1/b. On the exact flat fields,
 ||E S Q†ν||+||E S† Q†ν||≤ C_M b sqrt(s_E)||ν||.
Also E T Q†ν=(I+η E S E)^-1 E S Q†ν in ran E, and the leading inverse is a contraction by accretivity. Thus for the thermally normalized retained action difference at that actual field,
 |αη⟨Q†λ,S E T Q†ν⟩| ≤ C_M s_E ||λ||||ν||.
The signed/directional external source may be any specified original terminal vector; this is stronger than a rank-only correction bound at fixed terminal and remains valid arbitrarily close to AP holonomy cancellation.

For actual compatible global fine-link perturbations δ≤c/b relative to any flat toron, the uniform physical AP toron pivot gap ||S||≤Cb follows from covariant free Poincaré plus ||ΔD||≤Cδ, ||ΔQ||≤Cbδ. Resolvent gives ||S Q†−S_flat Q_flat†||≤C b²δ, also for S†, with the gauge frames matched. Consequently real perturbed field action difference is bounded by C_M (sqrt(s_E)+bδ)^2 ||λ||||ν|| and the adaptive rank≤4 pressure ratio is bounded as in B085_PHYSICAL_TERMINAL_ADAPTIVE_DETECTOR_FIRST_DERIVATIVE.md, all within the original fieldwise normalization. To obtain o(1), both s_E and bδ must vanish. This theorem does not presume that the original physical E_bad at b∼N actually has sparse site fraction.

## Why the compatible global flat cap cannot pay physical probability
The existence of ANY gauge in which every fine link is within c/b of the links of ANY flat toron necessarily implies that every original elementary plaquette chord is at most C/b. This eliminates the need to union-bound over gauge frames or toron choices. Use the accepted 3(V−1) independent elementary class-plaquette Haar integrations (running_massless_pressure.md upper-bound construction). The normalized reference probability of that necessary plaquette event is at most (C b^-3)^[3(V−1)], because an SU(2) chord cap O(1/b) has Haar volume O(b^-3). Original Wilson/collar normalized weight ≤1 and stripped physical body p̂≤1. The true unmodified body normalizer is at least the physical Z₀, which has lower e^-CV (1+β)^[-(9V+3)/2]. Thus actual body probability of ANY such globally compatible cap at physical b≈N, β≈log N is
 ≤ exp[−9(V−1)log b+ ((9V+3)/2)log(1+β)+CV] ≤ exp(−cV log N).
Conditional cap probability is correspondingly negligible on typical actual coarse fibers by Markov. This is an actual physical-measure obstruction to turning a globally compatible near-flat comparator into a typical terminal proof, not an objection to truly LOCAL conditioning or soft-mode occupation bounds. It is fully consistent with the high-probability LOCAL Chern softness theorem (which only needs a vanishing bad-box fraction at fixed comparison radius).

The exact flat source-support result identifies what one would need in the ambient ensemble: a locally dressed/delocalized control of BOTH old physical inverse source arms on the actual bad support, not merely softness, rank-four pressure with measured caps, or a small stabilized exit. No push or score change.


## Exact failure of a whole-unretained-arm o(b) hypothesis already on flat fields
Write F=I−P, and take spatially zero actual charged coarse momentum k_eff=k≠0. Native time aliases p_j=(k+2πj)/b and weights w_j=sin²(k/2)/(b² sin²(p_j/2)) have Σw_j cot(p_j/2)=b cot(k/2). From
 Σ_j csc⁴(x+jπ/b)=b⁴ csc⁴(bx)−(2/3)(b⁴−b²)csc²(bx)
(obtain by twice differentiating the csc² identity), the exact variance of cot(p_j/2) under these w_j is (b²−1)/3. In particular the genuine unretained fine source arm has norm
 ||F S Q†ν||² = [(b²−1)/3] ||ν||² / [(1+α)²+(α b)² cot²(k/2)],
using the exact physical contact-stripped neutral/charged flat time symbol −iγ₄ cot(p/2) and the same pivot resolvent. At physical b~N with fixed actual coarse AP k away from the covariant pole, this is Θ(b²) even for the literal trivial flat gauge background. The corresponding exact positive axial marked susceptibility α c_b^-1||F S Q†ν||² is Θ(b). Hence a proposed hypothesis that the ENTIRE F arm is o(b) is false even at the native flat reference, whereas restricting to a sparse site support genuinely improves it as above. This is why the actual right-exit detector should retain its geometric support and signed matching, not be replaced by an undifferentiated global F mass variance.
