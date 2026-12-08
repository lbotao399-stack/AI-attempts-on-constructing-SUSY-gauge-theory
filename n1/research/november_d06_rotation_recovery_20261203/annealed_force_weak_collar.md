# Actual annealed Wilson fermion Hessian and a weak-collar quotient comparison obstruction

Issue #300 D06 / PR #303, original Wilson–Majorana, human Renko6626. Input `078d62c51bc91c2b15afba4cfd06b9150089830a`; [compressed positive law](compressed_gibbs_heatbath.md), [guard means](gaussian_block_poisson_benchmark.md), [strict-negative transfer audit](dec09_stress_and_negative_component.md). Native Dot root, independent Astra source/analytic lanes, separate exact review. This is a further actual estimate on the original positive compressed representative and a limitation of one proposed comparison, not a complete physical angular estimate. No Codex.

## 1. Actual averaged fermionic Hessian row price

Use the strict subpole all-AP/physical-AP original Wilson history with fixed interior negative strip I_N=[−b_2/β,−b_1/β], 0<b_1<b_2<b_pole, β=4log N/K, at large N. Let μ_r be R78's actual positive compressed tag-free law of density proportional to exp(L), L=−β E_W+F_r. Here d~β³logβ, r~β²logβ, F_r is the compressed quarter trace of the monotone scalar log polynomial in Q=D^*D, the exact real adjoint Wilson D with retained seam. The native PR53 common good event and tilted oriented lift are at `548321c0d44bf166c895ad11d69bf25978425a54`, `wilson/signed_window/critical_mass_subpole_signed_chessboard.md` blob `f2f17d338387bba7ef075c905fcffe116fae9151`, Eq(1)–(5). On good, original p>0 and true D has least singular value c/β; off-good absolute/comass fraction O(exp(−cβ²)). Use the whole translated/rotated tagged positive allAP lift with G=(D+H)^−1 in [mass_selected_variance.md](mass_selected_variance.md) Eq(3). Its actual all-field singular count implies
```
V^-1 ||G||_HS² ≤ C(1+logβ+β²/V),   V=N⁴.                (1)
```
This is uniform on the strip, not dependent on the selected-mass covariance lemma (which is used later). The complete tagged law is translation-invariant, so the expected sum of the HS squares of site blocks in a fixed row or column is bounded by the same quantity. The compressed law is tag-free invariant and its gauge marginal differs in TV from that whole native lift by superpolynomial error, as in R78. The local closed words and their link derivatives cannot see the seam when 2r≪N.

For a fixed link e and fixed unit Lie color basis direction a, write X_(e,a) for the original left derivative. The analytic approximant satisfies the following fixed-degree jet comparison on every original common good field:
```
X_e X_f F_r = X_e X_f log p + O(ε_N)                     (2)
```
uniformly in all links/colors, ε_N superpolynomial in N. Indeed real original Q has gap c/β² and bounded top, choose analytic extension Q(z)=(γ5 D(z) γ5)D(z) under successive complex link shifts (algebraic transport inverse, not conjugation). On a polydisc of two radii c'/β², its bounded finite-hop difference from Q(0) is O(c'/β²). Hence T=1−Q/B_D² has norm ≤1−c''/β² there (decreasing c' if needed). The uncompressed trace-log series tail is ≤CVβ² exp(−cd/β²), uniformly in the tube, and Cauchy derivatives cost only fixed powers of β. This analytic branch is the original log p on real small shifts from the positive gapped field. The compression difference F_r−F_d has the all-real whole-trace uniform bound C V H_d exp(−r²/d) of R78. As a finite exponential polynomial under two group shifts of separately bounded real frequencies O(d), its off-real sup is bounded by that real sup times exp(Cd Σ|Im z|); Cauchy at c/d yields superpoly first/second jet errors, even if two directions on the same link do not commute. The exponential-type proof is the one in tag_free_scalar_loop_source.md §2. No differentiation of the native good event or tag. On all fields, F_r is a sum of bounded O(logβ) site densities of read radius Cr and degree O(r); only O(r⁴) terms read a specified link, so its first/second local ordered derivatives are bounded by fixed powers of β everywhere. Thus (2) transfers into expectations with a polynomial-in-N number of entries despite rare bad fields, without inverting D there.

On good, put G=D^-1, E_e the two endpoints of link e. Actual link derivatives D_e, D_f have norm O(1) and rows/columns in the twelve-spin-color site spaces of E_e,E_f. Mixed D_ef is zero when e≠f (D is affine in each transported hop separately, inverse adjoint derivative retained); on the same link its ordered derivative has the same bounded endpoint support. The original positive oriented log Pfaffian Hessian (2) is
```
H^f_(e,a),(f,b)= 1/2 Re Tr(G D_ef−G D_e G D_f).          (3)
```
The product trace is bounded by
```
C ||P_(E_e) G P_(E_f)||_HS ||P_(E_f) G P_(E_e)||_HS,
```
as follows by cyclic rearrangement, the support projections of D_e,D_f, their operator-norm bounds, and Frobenius Cauchy. Sum over f before taking expectations. Endpoint incidence is bounded independent of N; 2uv≤u²+v² reduces the row sum to C times Σ_(x∈E_e,y all)(||G_xy||_HS²+||G_yx||_HS²), plus the same-link trace term (bounded by the square root of a finite endpoint sum). This can be bounded with the actual lifted G everywhere positive in (1), since good G is the original inverse; bad jets of F_r are only polyβ and bad measure superpoly. Between μ_r and the tagged lift use TV for the bounded polynomial Hessian, not for an unlifted inverse off good. Taking expectations, all directions and links therefore obey the new actual row and column prices
```
sup_(e,a) Σ_(f,b) E_{μ_r}|X_(e,a) X_(f,b) F_r|
 ≤ C(1+logβ+β²/V).                                     (4)
```
The column proof uses the same endpoint trace and ordered same-link bound. No volume factor. This is a mean absolute Hessian bound of the *actual fermion log contribution*, not a bound on the full gauge Hessian spectrum or conditional all-exterior Hessian.

## 2. Actual deterministic-direction force and guarded conditional response

For any real deterministic array v_(e,a), put X_v=Σ v_(e,a) X_(e,a), S_v=X_v L, B_v=X_v F_r. Left Haar derivatives have zero divergence, with coefficients fixed independent of the field, on the full compact product. Exact normalized integration by parts with positive μ_r gives
```
E S_v=0,   E S_v²=−E X_v² L,   E B_v S_w=−E X_w X_v F_r. (5)
```
The Wilson plaquette second derivatives have bounded op row/column sums independent of volume (finite number of shared plaquettes, each derivative bounded). By (4) and absolute row/column Schur for deterministic v,w, the fermion term in (5) is bounded by C(1+logβ+β²/V)||v||_2||w||_2. Thus in particular
```
E_{μ_r}|S_v|²≤C β ||v||_2².                              (6)
```
This is uniform for arbitrary deterministic arrays, not just one link or finitely many marks. It retains the full fermionic force and the actual normalization. The mixed score identity bounds E B_v S_w, not E|B_v|² separately.

Now use R79's active block union and true conditional P_g under μ_r at the same selected mass (or separately average per-mass rates with the appropriate covariance price). Let b≫r, separated b-cubes, guard S_g of anchors with complete q_r reads in one active block, θ=|S_g|/V≥c. Write f=q_r−E q_r, sup S_β=O(β²). The actual covariance Fourier bound is M_N=Cβ^15/16 at a common selected mass. For the normalized Fourier source
```
J_g=V^-1/2 Σ_(x∈S_g) e^(−2πik·x/N) f_x,  m_g=P_g J_g,
```
any real deterministic v supported on held exterior satisfies X_v J_g=0. Finite-volume differentiation of the actual conditional density gives X_v m_g=Cov_I(J_g,S_v). Conditional Cauchy followed by global Cauchy and positivity yields
```
E|X_v m_g|≤√(E Var_I J_g) √(E Var_I S_v)
           ≤ C sqrt(θ M_N β) ||v||_2 .                   (7)
```
For an actual L² estimate, conditional factorization is exact across the separated active blocks. J_g is the sum over the guarded anchors in each cube and S_v is an exterior-only function plus a sum of separate block functions, since every complete log-action read intersects at most one active block and derivative reads do not enlarge it. The conditional variance of J_g is therefore at most
```
Σ_cube C (b⁴ S_β/√V)² ≤ C b⁴ S_β²
```
pointwise in the exterior. Another conditional Cauchy and (6) give
```
E|X_v m_g|²≤ C β b⁴ S_β² ||v||_2².                     (8)
```
If v is supported in an exterior subset which touches only one block's log-action terms, replace the deterministic b⁴ in (8) by b⁸/V (its single-block normalized source bound). These are actual guarded-source averaged force-response estimates with no *total volume* loss, but no negative power of b in the required high-resolution guard mean variance. The earlier deterministic-profile Bessel estimate of R81 cannot be applied with random held-exterior coefficients. In particular (4) is small against Wilson β times a fixed local form but not against a long-wavelength transverse stiffness β/b² at b≫r. A conditional coercive estimate relative to the actual covariant gradient, or source-weighted nonlinear cancellation at those modes, remains missing. No square of inverse quadratic-form comparison is used.

## 3. Center-quotient log comparison across even weak block collars

This section rules out a potential method of proving such a conditional estimate by simply comparing every held collar's density to a favorable collar by a polynomial multiplicative price. It uses the same actual compressed law, not a new reference probability measure.

Let I be the set of active stored-base links of one cube [0,b−1]^4, with 1≪b≪N and r≪b. On the exterior face normal 1, choose a collection S of tangential direction-2 links e=(y,2) with y_1=b, tangential coordinates at least two from each side, and pairwise coordinate-grid spacing 3. Thus c b³≤|S|≤C b³. For each e choose matching active edge f=(y−e_1,2). Edge e contributes exactly one plaquette with active reads, the normal-inward (1,2)-plaquette containing f; its other incident plaquettes are exterior-only. The separation ensures no plaquette contains two distinct selected parallel edges on a given sheet, nor e and f from different pairs. Set all other links I. Four reference representative configurations are indexed by α,γ∈{−θ,+θ}: each selected active f is Q_α=exp(iασ_3), and selected held exterior e is Q_γ. Use θ=c_0/√β for any fixed small c_0>0. All representatives have weak plaquettes (angle O(β^-1/2)); every noncrossing affected plaquette has half-trace cosθ independent of either sign (untouched ones are 1); a matched crossing has half-trace 1 and a mismatched one cos(2θ) by commuting opposite factors. Exterior-only terms are independent of U. This is an explicit field evaluation, not an assertion that its native m=0 good mark is absent.

For fixed held exterior Y, push the true conditional of the active fundamental links onto their adjoint SO(3) links by integrating independent center signs z_e∈{±1} on each active link. Conditional Haar disintegration gives half-sum over those signs independently. The exact compressed F_r is unchanged (all words are adjoint), including the original AP sign convention. Thus the unnormalized quotient density on representatives U is, up to a fixed constant,
```
e^{F_r(U,Y)} 2^{-|I|}
 Σ_{z in {±1}^I} exp[ Σ_p β j_p(U,Y) m_p(z) ],
 j_p=Tr(U_p)/2, m_p=product of z_e for active incidences in p.    (9)
```
Exterior-only plaquettes contribute a constant in U. At all four corners all nonconstant couplings J_p=β j_p are nonnegative. For such an arbitrary finite Z2 multi-spin model, high-temperature expansion exp(J m)=cosh J(1+tanh J m) gives nonnegative expectation of any monomial: the numerator is a sum of terms with nonnegative coefficients (a sign monomial integrates to one if its parity support is empty, zero otherwise). Remove the coupling of a specified monomial m; its expectation u under the others is ≥0. Restoring the coupling J gives
```
E_J m=(u+tanh J)/(1+u tanh J) ≥ tanh J.
```
This holds even with repeated plaquette monomials and held exteriors. Increasing one coefficient from J_0 to J_1≥J_0≥0 therefore changes log Z by at least (J_1−J_0)tanh J_0, at most J_1−J_0, by integration of its exact expectation derivative. For the change of exterior Y from Q_(−θ) to Q_(+θ), at U=Q_(−θ) the selected crossing couplings are decreased β→β cos(2θ); at U'=Q_(+θ) they are increased β cos(2θ)→β. All noncrossing active couplings coincide at all four corners. Hence the mixed four-corner log gauge center weight is at least
```
2 |S| β(1−cos(2θ)) tanh(β cos(2θ)) ≥ c |S|                      (10)
```
for large β with constant depending on c_0. This has already integrated away the active center signs, so is not a trivial artifact of the individual fundamental sign.

## 4. Pay the actual fermionic cross term at these weak sheets

The simple all-field finite-rank log tilt bound O(logβ)|S| in R79 would overwhelm (10); use the actual free Wilson dispersion and sheet geometry for the sharper result.

Set D_0=D_W(m) at identity links with the original fermion seam, and G_0=D_0^-1. On every allowed AP or periodic momentum p, for m in the selected negative strip and eventually m>−1/2,
```
D_0(p)^*D_0(p)=[(m+W)^2+Σ sin²p] I≥c(m²+W) I,
 W=Σ_j(1−cos p_j).
```
This is the exact Wilson dispersion identity in R81; the identity toron here is the trivial field, with no compensating seam holonomy. AP directions merely shift allowed momenta. In particular ||G_0||≤Cβ. Let P be the orthogonal projection on the *entire two normal sheets* x_1=b−1,b with all tangential sites and all 12 components. Every endpoint of each edited tangential link is in these sheets. The actual Delta=D(U,Y)−D_0 satisfies Delta=P Delta P, rank≤C|S| and operator norm≤C θ (each hop has bounded local degree, even if many links are edited). This holds continuously throughout the two-parameter rectangle α,γ∈[−θ,θ].

Use partial Fourier transform in the three tangential directions, with their actual shifted AP momenta. For each tangential momentum, a two-sheet block of P G_0 P at normal sites x_1,y_1 is N^-1Σ_{p_1} e^{ip_1(x_1−y_1)} G_0(p). By dropping tangential W≥0 and the unit phases, its norm is bounded by C N^-1Σ_{p_1}(m²+1−cos p_1)^-1/2 ≤ C(1+logβ+β/N). The elementary one-dimensional sum bound follows by comparison to dyadic or integral shells, m~β^-1 and N≫β. The same partial Fourier argument with the positive scalar G_0^*G_0=G_0 G_0^* inverse singular symbol gives
```
||P G_0 P||≤C logβ,   ||G_0 P||², ||P G_0||²≤Cβ,
```
since N^-1Σ(m²+1−cos p_1)^-1≤C(|m|^-1+1/(Nm²)). Only two sheet indices and finite spin/color dimensions are absorbed in C. These estimates do not require small tangential support and apply uniformly in the finite period; restriction to the sparse subset can only decrease the relevant operator norms.

Now θ logβ→0. The reduced matrix I+P G_0 P Delta (acting on the two sheets) is invertible by the Neumann series, inverse norm ≤2. The exact finite Woodbury identity gives
```
G=G_0−G_0 P Delta (I+P G_0 P Delta)^-1 P G_0,
||G||≤Cβ+Cβ θ≤C'β.                                      (11)
```
This proves a true original gap c/β along the continuous interpolation of these explicit fields, despite per-link perturbation θ larger than |m|. Orientation p remains positive along the path from flat: the original Pf is real, nonzero by (11), and at trivial field its AP orientation is continued from positive mass without any zero (the AP coordinate forbids the all-zero free momentum). By determinant factorization on the support and the convergent trace log,
```
|log p(U,Y)−log p(I,I)|
 = 1/2 |Re Tr_P log(I+P G_0 P Delta)|
 ≤ C rank(Delta) θ logβ
 ≤ C |S| θ logβ.                                        (12)
```
For the inequality, powers of P G_0 P Delta have rank≤rank Delta and norm geometrically decreasing, hence absolute traces are bounded by rank times norm. This is sharper than finite-log rank interlacing at these weak sheets. It uses the true original spin/color operator and says nothing about probabilistic dominance of this field class.

Since (11) gives the same singular gap c/β, R78's uncompressed spectral truncation and Chebyshev compression give uniform whole-trace superpolynomial error F_r−log p at all four explicit corners by the deterministic gap. No native mark-good assumption is needed for this comparison at fixed selected negative mass. Thus the absolute fermionic four-corner log difference is O(|S|θ logβ)+superpoly=o(|S|). Combining (9)–(12), let ν_Y be the true **normalized** conditional adjoint marginal in the active block, for the two held exteriors Y,Y'. Its log relative likelihood has the four-corner difference
```
[log(dν_Y'/dν_Y)(U')]−[log(dν_Y'/dν_Y)(U)] ≥ c |S| ≥ c' b³   (13)
```
for sufficiently large β. Normalizing constants cancel in this difference. Densities are continuous positive on the active adjoint compact group product (finite center sum is independent of lift choice), so the pointwise oscillation also forces the same essential sup/inf ratio at least exp(c'b³). This is much larger than any fixed polynomial in β and b, even on these weak representative fields with actual true Dirac gap c/β. The same failure for a raw fundamental comparison is easier; (13) persists after exact center integration, relevant to the center-blind scalar source. It does not exclude choosing an actual transported reference or a source-weighted small-relative-region comparison instead of comparing whole conditional densities on the same coordinates.

These are deterministic corners, exceptional for the native common mass-zero mark requirement and not claimed typical under μ_r. The deep-interior scalar mark's literal reads are unchanged in these four configurations; no lower bound on its conditional mean response, normalized covariance, or angular defect follows. In particular a genuine integrated/typical collar estimate is still available as a possible approach. This is a precise limitation of uniform bounded-density comparison, not a new project-level G obstacle.

## 5. Actual November supplier scope

Pinned QCD `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` `proof/YM/Primitives/SMALL_FIELD_EXTERIOR/Window.lean` blob `f6ac4e4d015606729522578e6adaef4412ab4471`: Pilot.gap/extended/issued L146–157+ require a uniform conjugated positive fluctuation Hessian on the common real small-field cube and bounded Haar tariff. `Squares.lean` blob `5766aec71279d5102113070650763c831b40884b` weighed L117+ gives weighted Neumann energy with those pointwise premises. A true fermion gap and annealed H_f row (4) do not imply a gauge fluctuation gap or absorb a logβ Hessian error into β/b². `proof/YM/Next/UV_STRESS/Grill.lean` blob `cef49485a2f9aac9c21d2429694e6073840719fd` Coarse/Credit/Furnace/provides_Grill L80–91,185+ requires actual fine-to-backward coarse reading all-reflection-copy root (same actual history) and arbitrary eventual ε; `Stack.lean` blob `5781419bf0b0e3a1c3cc0d5fba3ccf398360cd28` stack_product L121+ uses actual dependence hulls inside distinct chambers and conditional product, not independence of retained output. `proof/YM/Push/STRESS_FLUX/Matching.lean` blob `ee70199303951f09405eb675afb46f04cadfe2e0` Quotes L36–42 and Consumer.lean blob `14d7d6cb006b17c62a5e3e3fe768485465d08efc` ShellGate/Bridge/at_seed require the actual annular stress-center cluster root at physical powers h=3,4 and vanishing ε, not a static logarithmic force norm. No donor estimates imported without the true fluctuation/coarse-run hypotheses.

Read main 0ad8d368 and PR #268 33bb838 as in R81, no score/route change in this proof. The actual merged C15/C17 source audit R81 remains: m=0 unintegrated positive component or specified external valence rows do not yield original strict-negative q_r guard decay.

**Remaining:** derive actual source-weighted conditional guard mean variance ≤polyβ b^(-6−η) or sufficient physical angular signed pair price, e.g. bound the actual nonlinear gauge curvature/conditional Hessian propagation relative to its covariant gradients and prove integrated exterior smoothing. Do not infer from (4) or (6) a physical gap, cutoff-scale mixing, or (13) a physical counterexample. No full D06, tuned hierarchy or G change.

