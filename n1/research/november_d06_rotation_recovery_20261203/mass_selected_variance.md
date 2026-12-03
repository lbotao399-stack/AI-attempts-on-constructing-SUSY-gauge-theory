# Mass-averaged extensive scalar variance and one common subcritical source family

D06 Issue #300 / PR #303 input 644bf2a584c519e873020447e0fb0019bfe39e4c. Human Renko6626, native astra_measure, independent counterexample source/math review, root replay. No Codex. Actual fixed physical side P=Na, compatible even original strict-subpole N, β=4logN/K with fixed K>0; choose fixed 0<b1<b2<b_pole and I_N=[−b2/β,−b1/β] within the native range. This estimates original scalar mass covariance via actual signed normalization and reduces a source-compressed boundary cost to a⁴ polylog; usual engineering a^-3 still misses two powers. No chosen mass is asserted to solve the Ward condition.

## 1. Exact mass average without differentiating a lift

Let x=1+m, q_A(m)=V^-1 ∂_m log Z_A(m) be original signed all-AP one-site additive mass mark (translation invariant), V=N⁴. All Z_A positive on I_N by PR53 548321c0d44bf166c895ad11d69bf25978425a54 `critical_mass_subpole_signed_chessboard.md` (1)–(5). Finite Pf polynomial thus gives smooth actual derivatives. Write H_A(y,z)=connected original independent additive mass marks plus δ_yz q_A/x, precisely H1 of `frozen_loop_rotation.md` without its external factor a². Fourier unnormalized Hhat_A(k)=Σ_h exp(−2πik·h/N)H_A(0,h). Differentiating the original vacuum and local mark gives

∂_m q_A=Hhat_A(0)−q_A/x,  ∂_m(x q_A)=x Hhat_A(0). (1)

No derivative of a mark set, positive lift or Chebyshev approximation. `signed_scalar_spectral_bracket.md` §§1,3 at the input pin give Hhat_A(k)≤Hhat_A(0) from original all-AP single-site chessboard with real logmass profile and exact Hhat_A(0)≥0 from positive axial cyclic scalar trace and polar equal-slice excess. The latter is owner `n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md`@026868f6d646f1f81d6fb867048f63acaa0fe013 (blob eecb9d86fa26505c8309a86e16ac64873b96a35d) Eq3,4: primitive hole second derivative minus square ≥0 under the polar projection, plus centered cyclic positive trace. Only qualitative positivity, not the quantitative 1/16 bound tied to another calendar.

`subpole_bare_scalar_angles.md` B1 gives q_A(m)=s_(N,δ)+O(β^-1/16), δ=β^-1/16, same deterministic free massless periodic regularized scalar independent of m, bounded uniformly; source comparison to allAP uses H2 of `frozen_loop_rotation.md`, all-field gapped seam comparison and rare source comass. Constants uniform on I_N. Thus change of xq_A between its endpoints is ≤Cβ^-1/16. Since x bounded below and Hhat_A(0)≥0, integrate (1):

∫_(I_N) Hhat_A(0;m) dm ≤ Cβ^-1/16,
|I_N|^-1 ∫_(I_N) Hhat_A(0;m) dm ≤ Cβ^15/16. (2)

At least half the interval satisfies Hhat_A(0;m)≤2Cβ^15/16 (Markov), so choose a single m_N there, independent of f or any source roster. All mass averages below with profiles held fixed in m and a fixed cutoff. This selection alone gives no tuning guarantee.

## 2. Trace-square loop payment and uniform spectral covariance

At each m hold actual deterministic alarm and its positive lift fixed when reading marks as H2. Let G=(D+H)^-1, q_y=½tr G_yy, ℓ_yz=−½tr G_yz G_zy. Use the entire translated/proper-hypercubic tagged allAP lift μ̄_A of H2/H3 (between-tag covariance retained). K(h)=Cov_(μ̄_A)(q_0,q_h), ℓ(h)=E_(μ̄_A)ℓ_0h. Native B2 site blocks O(1); B3 spectral count of singular values of D+H below s is ≤C(1+Vs²) for s≥c/β (accretive comparison with covariant Wilson heat trace and all-field gap). Divide singular values from c/β to O(1) into dyadic shells. On shell [s,2s] contribution to V^-1 ||G||_HS² ≤C[1+1/(Vs²)], summing O(logβ) shells and a geometric lower-edge term gives the improved loop receipt

V^-1 ||G||_HS² ≤ C[1+logβ+β²/V]. (3)

By translation of complete tagged law, cyclic product trace and Frobenius Cauchy–Schwarz,
Σ_h |ℓ(h)| ≤(2V)^-1 Σ_yz E|tr G_yz G_zy| ≤(2V)^-1 E||G||_HS². (4)

This improves the earlier β⁴ absolute row estimate and needs no local covariance decay of gauge fields. H2 uniform per-pair rare error O(β² exp(−cβ²)) plus positive lift normalization gives
Hhat_A(k)=Khat(k)+ℓhat(k)+ E q_0/x + O(Vβ² exp(−cβ²)).
PSD of the actual positive gauge mixture implies Khat(k)≥0. Use the exact signed chessboard bound above, (3),(4), bounded q to conclude all k simultaneously

0≤Khat(k)≤Hhat_A(0;m)+C[1+logβ+β²/V]+O(Vβ² exp(−cβ²)). (5)

No susceptibility estimate inferred for arbitrary tuned m, no claim Khat(k)−Khat(0) is small.

## 3. Actual tag-free complete source and common variance bound

Use `tag_free_scalar_loop_source.md` §1 at the input pin: q^n_x=½tr_site D†P_n(DD†), real gauge invariant scalar finite closed adjoint hopping words length≤2n+1, n=ceil β³; all-field sup S=O((n+1)β)=O(β⁴) and good-event q^n−q bounded Cβ² exp(−cn/β). Off-good probability O(exp(−cβ²)) under actual positive lift; original signed law on same bad event controlled by its undivided absolute comass. Thus replacing both q slots by tag-free q^n in covariance costs O(polyβ exp(−cβ²)) per pair uniformly in m. Positive fixed aligned lift and complete tagged lift also differ only superpolynomially for the bounded gauge function q^n (both agree with same original signed normalized gauge-law readings up to the rare error); even after rank V covariance-operator cost it remains superpolynomial. Its finite closed words are shorter than N and hence cannot wind; AP sign per contractible loop is +1, so scalar q^n is exactly same gauge function on allAP and physical thermal AP. Gapped native seam ratio (PR53 same commit) transfers the actual gauge-only positive laws with superpolynomial error. Consequently (5), as an upper covariance-operator bound with an extra O(a^p) for any fixed p, applies to q^n under the actual physical AP fixed-tiling lift; no claim that its tag-fixed density is itself translation invariant.

For any complex lattice test f put ||f||²_a=a⁴ Σ_y |f_y|² and Q_f=a⁴ Σ_y f_y(q^n_y−c_y), with arbitrary deterministic center (variance independent of c). Parseval in the invariant mixture, then the covariance operator comparison gives

Var_(lift,T) Q_f ≤ a⁴[Hhat_A(0;m)+C(1+logβ)+O(a^p)] ||f||²_a. (6)

Here Var=E|Q−EQ|². Constants fixed P and native margin; all f on the same cutoff lattice, not just fixed profiles. Hence from (2), interval-averaged Var and Var at each selected good mass m_N satisfy ≤C a⁴ β^15/16 ||f||²_a. Selection common to all source profiles. This is stronger than pointwise logarithmic concentration of the local mark, but it is only extensive smearing variance, not an annular covariance pointwise estimate or low-momentum difference estimate.

## 4. Actual diagonal boundary and original subcritical source scale

For a guarded strict plus support, complete read q^n stays inside plus since an→0. Use `diagonal_boundary_kernel.md` at the input pin with R=ceil β³, true comparison density tilt relative to original physical AP positive lift exp(±2η_R), η_R superpolynomial. Variance minimizes over constants, so Var_tilde Q_f≤exp(2η_R) Var_lift Q_f by choosing the original positive lift's mean. Conditional expectation g_f under the actual comparison half law (equivalently E_tilde[Q_f|B,s+]) is an L² contraction on centered functions. J_R reversible Markov contraction with exact B-only involution and reducing ker P_B. Since constants even and J_R− norm≤1, the required combined negative cost for this particular source obeys

||(P_B g_f)_odd||² + ⟨g_f−P_B g_f,(J_R)_−(g_f−P_B g_f)⟩
≤||g_f−ν_R g_f||²≤Var_tilde Q_f≤C a⁴β^15/16 ||f||²_a (7)

at the selected common mass, also averaged. This does not contradict the exact −1 sector in general B-only functions; it bounds only actual smeared source compression. Physical a^-3 would require a^(6+p) for bare f to give the previous sufficient vanishing negative-form criterion and gives here only an upper O(a^-2β^15/16) after multiplication. No claim of physical positivity at that scale.

There is an actual weaker engineering source family. Let r=2−δ0 for any fixed δ0>0, M_y literal original additive Berezin mass mark, q_T(m) its exact signed thermal mean, F_r=a^-r a⁴ Σ_y f_y(M_y−q_T). Suppose f is a fixed smooth compact half test separated from both cuts and its reflected support at physical distance≥ηP. The direct reflected fermion loop in H2 is bounded by exp(−cN/β) times fixed polynomial source cost from B2 (no diagonal contacts, disjoint supports). Same good/bad undivided mark comparison and q^n replacement give original centered scalar reflected Gram equal to the positive-lift centered gauge-only Gram of a^-rQ_f plus O(a^p), any fixed p using the actual signed center (difference of positive mean superpolynomial). Cauchy–Schwarz with reflected positive variance and (6) (or boundary (7) with its centered overall mean) gives at the common selected m_N

|⟨ΘF_r F_r⟩_original| ≤ C_f a^(4−2r) β^15/16 + O(a^p)=O_f(a^(2δ0) β^15/16)→0. (8)

The same absolute bound holds after mass averaging and for any two guarded fixed profiles by CS, or finite Gram matrix by linear combinations. This is actual signed diagonal approximate reflection positivity by vanishing at any fixed weaker scale a^(−2+δ0), not a nonzero propagating physical source, not the canonical a^-3 mass, and not tuned D06. It shows an actual volume improvement to the gauge-compressed negative cost, with exactly two powers still missing at engineering a^-3. Owner `NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md` concerns one-slice spectral pressure in compact transition bands, and `RG_NATIVE_MULTILEVEL_COVARIANCE.md` gives conditional fresh-noise martingale decomposition but leaves ancestral covariance. Neither supplies these missing powers for the physically normalized low-momentum covariance difference. No variance control of selected mass uniformly over unrelated Ward root, no continuum/volume conclusion.

Evidence: actual strict Lean4.36 5 declarations standard axioms only, Python exact 405+289+10125+26244=37063 checks, root independent replay. Independent mathematical review by counterexample PASS. No full analytic formalization.
