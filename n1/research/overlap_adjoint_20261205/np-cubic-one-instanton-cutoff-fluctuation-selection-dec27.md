# One-instanton rank, chiral cutoff improvement and the first possible fluctuation coefficient

27 December 2026 UTC. Signed 947_breaking_scope. Research only, no repo edits/grade. Inputs: exact raw FD defect np-raw-FD-descendant-EOM-match-dec27.md; smooth high regularity and quantitative overlap sampling np-minimal-index-overlap-quantitative-sampling-dec27.md; explicit smooth rank/B-row perturbations np-minimal-index-explicit-pilot-and-B-row-audit-dec27.md; BPST primary-source local rank2 audit np-cubic-saturated-curvature-moment-C14-obstruction-dec27.md §5. This is a fixed smooth cutoff estimate and formal semiclassical selection/allowance, not an actual interacting gauge integral.

## 1. Chiral improvement of the smooth cutoff defect (a², not merely a)

Fix a smooth connection and fixed physical box. Let D_a be literal half-overlap, W=B+K, B parity-even under chirality Γ and K parity-odd. Q=H²−1=W*W−2B, Q_even=B²−K²−2B, Q_odd=[B,K]. From exact fixed-smooth covariant difference bounds, B=O(a²) H^{m+2}→H^m, K=O(a) H^{m+1}→H^m, hence Q_even=O(a²), Q_odd=O(a³) with the corresponding fixed Sobolev derivative losses. Gap functional calculus and smooth-coefficient finite differences bound analytic functions of H² in each fixed H^m (as prior proof). Expand exactly
 |H|^-1−I=−Q/2+Q² f_2(H²),
with f_2 analytic on common positive spectral interval, and
 2D−K=B+(W−1)(|H|^-1−I).

For exact chiral kernel v, opposite-chirality projection of B and Q_even vanishes; the nonzero linear terms are Q_odd and K Q_even, each O(a³), while BQ_odd even-higher O(a⁵), KQ_odd parity-even, and Q² f_2 bounded O(a⁴) on higher H norms. Uniform smooth-family zero-mode H^m then gives
 ** ||γ·∇_c v||_{H^m} = ||K v/a||_{H^m} ≤ C_m a². **
Use local chart/parallel transport version and cutoff margins as prior proof. This improves the universal rough-gauge bound only under fixed smooth geometry; no claim of a² bound on interacting ensemble.

Leading coefficient can be computed exactly. On sampled smooth sections covariant T_μ=e^{a∇_μ} as a formal Taylor series from exact edges. Put K₁=Dslash, B₂=−Δ_cov/2, K₃=Σ γ_μ∇_μ³/6. Then
 W=aK₁+a² B₂+a³K₃+…,
 Q=a²Q₂+a³Q₃+…,
 Q₂=Δ_cov−K₁², Q₃=[B₂,K₁].
Opposite-chirality part of (2D−K)/a has leading a²/2 (Q₃−K₁Q₂). For continuum zero mode v with K₁v=0 this equals −a²/4 K₁Δ_cov v. Uniform smooth lattice derivative convergence from prior quantitative proof ensures the leading coefficient on aligned exact kernel vectors converges to this continuum expression (use enough fixed H^m orders). Thus the previously defined projected E_cut/a² on exact lattice zero modes converges to the physical local operator row
 ** E₂(v)=¼ F_{++} K₁Δ_cov v + ½Σ_μ C^μ[(∇_μ F_{++})(∇_μ² v)+(∇_μ² F_{++})(∇_μ v)] **
with invariant color contraction and the correctly raised dotted spin projection on the first term. C^μ are fixed native plus-spin derivative matrices. The second term is exact leading expansion of the average-versus-point product rule. The first term sign is positive for E_cut=F(γ∇_c−2D/a)X+E_av (opposite projection of 2D−K is negative on continuum kernel). Higher chiral parity terms can be expanded but no all-order estimate needed.

## 2. Double vanishing at an anti-instanton saddle

The user's projected q_-O/F_{++}² probe paired with cubic conjugate has occupied right zero modes and ν=−4 in our convention. Its pure anti-instanton BPST core has F_{++}=0, opposite duality. All three terms of E₂ vanish on that smooth background, regardless of the zero-mode profile. For literal centered symmetric clover, F^a_{++}=O(a²) on the smooth opposite-duality BPST connection and its fixed derivatives, because the four plaquette orientations cancel first odd displacement term. If using a non-symmetric one-sided curvature stencil its artifact may instead O(a); this statement is specific to centered symmetric clover. Combining with the O(a²) projected kernel derivative and average defects gives smooth classical E_cut=O(a⁴) for that exact opposite-duality field under the regularity assumptions.

Independently explicit BPST SS/SC zero-mode evaluations have rank≤2 at each point, so the local three-right-mode cubic exterior factor T̄_0 vanishes exactly. This is true after local smearing; not for three distinct positions. Consequently the continuum classical one-instanton term of every primitive degree-four B/T̄ and flux–O/T̄ numerator is zero (including the independent derivative-current contamination). For E_cut this rank vanishing is in addition to curvature duality and cutoff suppression, not a substitute for it.

The actual glued small torus connection is not exact BPST globally, nor exactly selfdual/anti-selfdual. Its local zero-mode evaluation approaches BPST on rescaled core as ρ→0 but can have rank3 even before explicit perturbation. Finite-grid cubic wedge at nominal saddle similarly may have cutoff artifact. Do not use exact pointwise BPST rank as an exact AP finite-box selection. Furthermore R⁴ BPST Weyl kernel sits at threshold of noncompact essential spectrum; differentiable isolated kernel projection for arbitrary fluctuations in R⁴ is not supplied. The following expansion is conditional on a valid IR-regulated/weighted smooth saddle prescription with controlled zero-mode continuation, gauge/collective coordinates removed, and fixed physical smooth fluctuation modes, not the full rough lattice measure.

## 3. First possible Gaussian fluctuation term and exact spin/color allowance

Write smooth fluctuation A=A_inst+g a_1 (canonical small gauge amplitude), and suppose the four occupied modes vary differentiably in the stated regular prescription. Expand the continuum leading cutoff row and cubic exterior factor:
 E₂=0+g e₁[a_1]+O(g²), T̄=0+g t₁[a_1]+O(g²).
The first zero uses opposite curvature, the second uses SS/SC rank. e₁ and t₁ are linear functionals of the perturbation, valued in K* and Λ³K* respectively (including actual derivatives of the kernel basis where needed). At fixed cutoff and smooth mode bound the primitive charged E_cut wedge has first possible coefficient
 a² g² [e₁[a_1]∧t₁[a_1]]_top,
plus higher cutoff/saddle-approximation terms (e.g. centered clover artifact a⁴; finite-volume deviation of T₀). At ideal exact BPST neither a²g⁰ nor a²g¹ term exists even before Gaussian integration. In settings with a small nonzero base row or base cubic artifact, a single centered Gaussian fluctuation averages to zero when the background is fixed and collective/gauge constraints remove zero Hessian modes; products with measure/action/source odd expansions can contribute at the next even order. No positivity or nonzero coefficient established.

In a finite collection of gauge-fixed smooth fluctuation modes a_1=Σ_j ξ_j a^{(j)} with centered Gaussian covariance C_ij, the first potentially nonzero ideal coefficient, before multiplicative physical normalizers, is exactly the signed contraction
  a² g² Σ_{i,j} C_ij [e₁(a^{(i)}) ∧ t₁(a^{(j)})]_top
times the leading complement Pfaffian/instanton weight and the collective-coordinate measure. Additional other terms at same weak order must be included if cutoff/IR base artifacts retained. The ideal leading E₂ and T̄ both zero means first-order action/measure factors alone cannot create a lower coefficient. A Gaussian covariance is positive as a matrix, but this contraction pairs distinct forms and matrices; positivity does not determine sign.

Collective color orientation: common SU2 gauge rotations act by real SO(3) on color, preserve color epsilon and invariant bilinear, and transport the kernel Pfaffian volume consistently. The gauge-invariant B/T̄ determinant is unchanged after rotating the full connection and fluctuation, so integrating collective gauge orientation gives no universal cancellation. Spacetime translation/rotation at separated positions: a true covariant (3/2,0)×(0,3/2) correlator on rotationally invariant backgrounds is allowed by the diagonal SU2 stabilizer; unique tensor is proportional to Sym(x-y)_{α dotα}(x-y)_{β dotβ}(x-y)_{γ dotγ} times a radial scalar. Choose matching reflected polarization; an incompatible component may vanish at a special separation, not all components. Orientation reversal exchanges ± instanton sectors and conjugates phased observables, not automatically zero in either sector.

At finite lattice E₂ second term is hypercubic, not Spin4 scalar. Its rotation-average uses the exact normalized Haar identity
 ∫_{SO(4)} Σ_i (R e_i)_μ(R e_i)_ν(R e_i)_ρ(R e_i)_σ dR
 = (δ_{μν}δ_{ρσ}+δ_{μρ}δ_{νσ}+δ_{μσ}δ_{νρ})/6 .
This follows by uniform sphere fourth moment with denominator d(d+2), sum over d=4. Thus rotational averaging the lattice-axis tensor retains a covariant component and does not simply annihilate all a² terms. An actual finite AP box possesses only discrete rotation group; continuum angle average is a formal smooth saddle option, not automatic for that box. Translation/size/relative collective integrals can still yield cancellation or sign; no exact sum claimed.

## 4. Local linear-response allowance witness (not actual gauge Hessian)

The wedge algebra does **not** identically annihilate the candidate bilinear fluctuation coefficient. A constructive conditional witness uses the local radial-cone rank-deformation calculation on BPST profiles (same short-distance Green principal term as prior smooth torus construction, subject to the differentiable IR prescription above).

First perturbation a_T supported near x0 is the cone used to create a third highest-spin color row. At BPST only two SS color covectors nonzero at x0; first derivative of cubic wedge is SS1∧SS2∧lδEval, with nonzero SC component supplied by cone. Hence t₁(a_T) is a nonzero 3-form, whose one-dimensional annihilator v_* lies in the SC span in this ideal frame.

Choose y≠x0 close enough to center and outside cone support. Add a second local real gauge perturbation a_E supported tiny ball around y,
 (a_E)^a_λ=t^a e_λ [r·(x−y)]³/6 χ((x−y)/ε),
χ=1 near0, smooth compact, choose r=e4. Its value, first and second derivatives vanish at y; the third jet gives ∂_μ² δF_{++}(y)=t C_{++}(r∧e) r_μ²; δF and ∂δF vanish there. Thus direct e₁(a_E) on v_* is solely the second average term
 ½ C_{++}(e4∧e) Σ_a t^a C⁴ ∇₄ v_*^a(y).
There is a real e with C++ nonzero since real part of a highest selfdual form is nondegenerate on real vectors. At center SC derivative in direction e4 is the nonzero SS color-spin map of its parameter. For any nonzero SC parameter, the symmetric three color-spin matrices span all symmetric 2×2 spin tensors; pairing their image with nonzero C⁴ dotted row cannot vanish for all three. Hence choose real color generator t with this expression nonzero and y nearby by continuity. This proves e₁(a_E)∧t₁(a_T)≠0.

e₁(a_T) at y is zero because its δF and derivatives vanish there, and base F+=0 makes derivative of kernel irrelevant in E₂. The contribution t₁(a_E) at x0 is O(ε⁷) from the smooth separated Green kernel times amplitude O(ε³) and support volume ε⁴; local cubic derivative finite. Thus for sufficiently small ε, e₁(a_T+a_E)∧t₁(a_T+a_E) is nonzero. A centered one-dimensional Gaussian along this combined real perturbation has nonzero expectation of the displayed quadratic exterior coefficient (variance multiplies it). Gauge-pure directions have zero derivative of these invariant zero base wedges; the exhibited nonzero directions are not removed by a pure gauge reparameterization. This is an *algebraic allowance* witness under a regular smooth projector prescription, not actual positive gauge-Hessian covariance. The real physical Gaussian integrates all allowed modes with its specific covariance, so cancellations may still occur; the witness is not a lower bound for that integral. If the chosen IR prescription changes base BPST rank or F+ exactly, the simple ideal zero-base expansion must be adjusted as above.

## 5. Gram subtraction and physical interpretation

For fixed raw FD normalization, the difference B−∂J is exactly the E_cut row plus overlap EOM whose minimal saturated insertion is zero. Physical Schur/Gram test also subtracts the neutral projection along exact D using cross Gram G_TD in same reference. In formal BPST smooth expansion, that charged cross is itself rank-forbidden at classical saddle and its D leading opposite curvature vanishes, while neutral cutoff artifacts may begin at a². Therefore this subtraction can contribute at the same a²g² weak order and cannot be ignored if computing a genuine coefficient. Exact fixed-background E_cut wedge above is only the primitive numerator; actual neutral Gram, composite source continuation and physical normalizers must be matched. Conversely in the matched descendant prescription q_-O=κD exactly, so the independent cubic Schur residual vanishes without any instanton calculation.

The fixed-smooth suppression and formal leading fluctuation allowance cannot be transferred by summing over rough modes: earlier weak positive mass-pair moment criterion remains unproved and actual continuum cutoff/volume order differs from semiclassical fixed-mode expansion. No signed one-instanton full Hessian integral, no beyond-all-orders coefficient, no grade change.

Signed 947_breaking_scope.
