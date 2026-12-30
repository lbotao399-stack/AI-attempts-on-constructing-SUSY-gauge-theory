# Exact local η derivative through November window expansion (one hit)

Follow-up to np-localized-adiabatic-source-rootwise-proof-dec27.md. Source November PDF pinned blob 693327be07b624cd7c98344da10f6c6bab533fbb, text pp. 121–126, 134–159: §§10.3–10.4, (10.15), (10.17)–(10.27), (11.1)–(11.9), (12.1)–(12.10). Occupied Components §2 uses g=y^{-1/2} fixed on complex parameter lines; Integrand §§1–3; Reset §§2–4; Marked §3; #880 Trace-action §2 (linear parity). No repo edits; no claim of coefficient.

## 1. Correct local wave (important correction to prior note)

The P_+ in Integrand §1 wave A_0=P_+−1/2 is the **fixed chiral coordinate subspace**, NOT the occupied band H=P_M. This is explicit in Wave §2 Eq(3), D=−(1−P_M)P_+P_M and scalar derivative dim G_+/2−Tr(H A_0 H). The correct localized wave is therefore the exact full wedge

   exp(η ż tr(P_+F)/2) ∧ exp(−η ż (P_+−1/2)F),

where F is multiplication by the real site profile, commuting with fixed P±. This preserves the filled fixed-plus bra on every ket by determinant cancellation. It reduces to the **actual** global wave at F=1. The earlier proposal with occupied H instead of fixed P_+ would not be correct. No extra projection-square identity on extended off-cap kernels is needed. For localized derivative of actual rectangular λ,Y and ordered word substitution, insert one diagonal F at the original row in the explicit matrix derivative (inverse derivative −M⁻¹δM M⁻¹). Curved transfer row sums and their derivatives pay one marked endpoint and its physical first moment. Exact inverse word map must also be differentiated. The paired particle/hole row conventions and linear Pin covariance of #880 are retained. This is a genuine auxiliary transformation, not a new fit.

## 2. Local affine rows BEFORE completing the square

Fix the original selected geometry, tag data, active projection P, frozen links, and all predicates. Use the full weighted row label z=(h,r) of (10.15), including channel and signed orientation, physical root z, original predictor/path/selection dependency support. Assign profile f at that actual plaquette or noise root (same value for corresponding channel orientations). Write its weighted vector L_z a+j_z^0. Relative derivative multiplier is ε_z=dotβ f(z)/β, using exact baseline input β; |dotβ| bounded, β~g⁻². The same scaling applies to all original quadratic rows because they arise from the fine action and normalized gauge noise with the same input coupling. The output subtraction is tracked separately on its own roots. Higher classical rows, direct clipping prices outside affine selection and normalized noise scalar are also differentiated at their original roots.

At baseline the precision and source are A=P L*L P+I−P, j=P L*j^0. On real η near zero set

   A_η=P Σ_z (1+η ε_z) L_z*L_z P+I−P,
   j_η=P Σ_z (1+η ε_z) L_z*j^0_z.

No change of selection or tree. Positive gap persists by comparison to original positive Gram when |η ε_z|<1/2. Every principal submatrix keeps the full original crossing Gram rows, exactly as Lemma 10.5. We use the same fixed comparison g=y⁻¹/² or actual β scalar consistently; e.g. the actual quadratic is (β/2) a*A_η a+β j_η*a, with reference covariance β⁻¹ C_η. For constant f=1, A_η,j_η scale by actual uniform relative coupling on active coordinates; inactive identity does not affect the physical Gaussian. The corresponding conditional mean is unchanged and covariance rescales by β/(β+η dotβ), exactly Components §2. All normalized scalar differences from moving a uniform factor between s_β and determinant are field-independent.

For each z the η-hit (without profile) has block coefficient

   δ_z A_{ij}=(dotβ/β)(P L_z*)_i (L_z P)_j,
   δ_z j_i=(dotβ/β)(P L_z*)_i j_z^0.

Lemma 10.5 proof explicitly derives absolute **row/column** bounds for L from the curvature row, dV̄ and QV̄; its path derivatives retain native fine length and polynomial support powers. Hence after a fixed decrease of decay rate c, sums over j,z with weight exp[c(d_L(i,j)+d_L(i,z))] are bounded C_L g² uniformly in i; similarly δ_z j with exp[c d_L(i,z)] is C_L g² t. Directions through k=6 retain τ(i)^k and the old normalized bounds, by the same product derivative (10.17), with no extra link derivative order for η. Physical row-to-anchor first moment costs a_s times fixed power of b or path length. All support arguments of z are already in the original Gram matrix dependencies; this is more than an entrywise matrix norm assumption.

## 3. One-hit windows, determinant and mean (actual (10.18)–(10.24))

Define R̃_{η,u} by the same principal-window column inverse (10.18), all old rows and predicates unchanged. C_η=(R̃_{η,0}+R̃*_{η,0})/2, mean ā_η=−R̃*_{η,0}j_η. Its derivative on one window is literally

   δ_z R_O(u)=−R_O(u)(δ_z A|O)R_O(u).

Use the same resolvent decay (10.21) twice and the weighted row sums of §2. A marked row endpoint can be far inside or just beyond the boundary; its old complete dependency paths are in the window record. Polynomial moments in every intervening distance are paid by spare decay. The sum of derivative row norms and marked root moments is O(g²/(1+u)²), with normalized link-direction bounds by ordered partitions as in (10.21). Because E_{η,u}=(A_η+u I)R̃_{η,u}−I has identically zero ith column entries inside O_i for *every η*, a derivative there is exactly zero. Outside it the original boundary formula in Lemma 10.6 forces a resolvent path from i to its window edge; δ on either A or R retains this spanning distance. Consequently δE retains exp(−c_L b) times g² with the same support moment and 1/(1+u), after fixed decay decrease. Similarly E=A_η C_η−I. Mean derivative costs O(g² t); residual A_η ā_η+j_η retains O(g² t exp(−c_L b)) by the original identity R̃*−A⁻¹=E* A⁻¹ with one inserted row. These bounds hold for formal seed sectors because original gap holds there, not only physically realized configurations.

Differentiate (10.24) on its *ordered* labels: local log block derivative δlog A|O=∫_0^∞ R_O(u) δA|O R_O(u) du, trace rooted at its original x; tails have one hit on R̃ or one of n E factors; quadratic ratio one hit on E-chain or final A; linear ratio one hit on mean residual. Old resolvent and seed-support reserves pay n and one support moment. Each differentiated long chain retains exp(−c b). The reference flat determinant in (11.3) may be localized by the same fixed flat row weights; its derivative is field-independent and cancels in connected expectations. In (11.4) paired local log terms retain both endpoints and their derivative hits; no claim that unpaired diagonal terms are exponentially small (only O(g²), sufficient). A uniform input coupling extraction may alternatively keep the original Aflat unchanged and vary s_β; differences are scalar only.

## 4. Gaussian and hard-factor derivative on the unchanged component

For each exact finite component the marginal on its list of read coordinates I is Gaussian with covariance Σ=β⁻¹ C[I,I]. The I-list already includes every query and dependency window; changing η preserves zero cross-covariance for disjoint components, since every R̃ column has same window. Work at the actual held-U split (12.6), differentiating only smooth dependence and the normalized marginal density. Hard indicator/K arguments stay fixed when held; unheld regular coordinates move by δā at fixed Z, handled by the same chart velocities of Lemma 10.8 / (12.6). No derivative of predicates, branch choice or geometry.

For the fully held real marginal, centered Gaussian score is exactly

   −½Tr(Σ⁻¹δΣ)+(δμ)^TΣ⁻¹(a−μ)
       +½(a−μ)^TΣ⁻¹δΣΣ⁻¹(a−μ).

On mixed held/free coordinates the old change of variables (12.6) adds the known chart/mean terms; since g comparison is held fixed, no singular extra scale. Σ⁻¹ bounded by Cβ on any principal margin, δΣ=O(g²/β), δμ=O(g² t), so the score (after return to original Z) has L² bound p g² (1+size Γ)^C, with one marked root and first distance moment from §§2–3. Any mixed normalized link derivatives through six are products of inverse derivatives and velocities as in (12.7), one η-hit, same bound with a larger fixed polynomial. The marginal precision inverse need not have pointwise short support: all indices lie in the complete component's recorded I and every contributing z belongs to its old dependency windows. Thus its root-to-output distance costs the component diameter plus b, already paid by the spare connected exponent. No derivative of hard links or indicators. The same argument gives the p g² bound when all variables are unheld, using normalized Gaussian score plus δμ directional derivatives of regular factors.

In a component with a required seed use exactly the one retained compulsory (11.5) estimate. One derivative of its exponent is a sum over original local score rows, bounded by fixed powers g^−1, support/size and Z on actual charts; absorb in a decreased seed rate by (12.8), yielding pg² times a still-exponentially-small rate. For regular optional raw action/noise insertion at its actual row, the principal weak profile makes each defect O(p t); raw score and normalized derivatives through six are O(p t²)=pg². If the remote test fails, retain its deciding seed. Otherwise the principal/raw difference only where the same protected large-Z event occurs, via the split (11.6) with score's entire argument list. Group repeated large-coordinate events exactly once as §12.1; pg² bound follows after remaining tail exponential pays polynomial. The normalized noise constant is bounded C/β by Components §2 and cancels connectedly; its physical row uses the same predictor Q and site/bond tags. Long base/curvature score factors have actual coefficients from §12 table with one β removed, and spare native length still pays their marked moment. No new unknown analytic link neighborhood of hard tests.

Differentiate finite truncation of the same integrated gas (11.9), followed by its connected logarithm and exclusion restoration. The derivative choices at one marked occurrence convert exponential factorial as in Marked §3. One-hit Gaussian score has component-level size p g² and one polynomial in size; (12.9)–(12.10) and fixed support-exponent reserve pay that polynomial and first support moment. Do not attach p to every unaffected factor. One-hit row/word path from localized wave as §1 is analogous, with leading |ż|, inverse derivative row support, actual graphs, signs and send/acceptance. This gives a source-tagged derivative list whose ordinary absolute hit is p g². The termwise scalar reference extraction itself is not bounded by this hit norm over volume; it cancels from connected derivative.

## 5. Compare to uniform coefficient derivative without arbitrary list matching

Each localized η derivative is linear in f(z) at the *original* hit, including if z comes from a row inside a Gaussian marginal's window. Its uniform constant-profile derivative is exactly the derivative of the original output coefficient on its existing label, because uniform A/j scaling and local wave reduce to actual original uniform coupling/wave, and every truncation, support and regrouping is the same. The original window record already includes boundary Gram rows and all selection/query data for a hit. For an auxiliary localized variation a possible extra row-root value f(z) is represented as a source mark on that existing dependency record, not a new arbitrary output label.

Reset operations then apply exactly as prior note: derivative local clover readings and constant subtractions are at original anchor, signed masks remain, unit classical atoms plus/minus and same artificial padding are kept. Uniform numerical d_loc,d_q,W-fit derivatives are frozen, no local refit. Local variation can apply derivative of those uniform subtractions with f at the relevant same root; their add/subtract pair is a literal identity. If an algorithm aggregates clover responses at root first, retain the derivative sublabels until afterward; translation covariance yields identical uniform scalar per root, not an uncontrolled redistribution. The localized wave physical bra identity is independent of subsequent source regroupings.

Subtract f at output root from f at original hit: difference costs Lip(f)·a_s times old component cover/length moment. At scale resolution ρ̃_s=r L^{-ν(s−q)}, obtain

   ||R_s||_{2,s} ≤ p_s g_s² a_s/ρ̃_s,   R_s(1)=0.

The actual linear parity of #880 and proper signed-permutation averaging kills first-profile neutral axial V3, as previous note §4. Thus no unsummable derivative-V3 exponent. Fine sum after q'=q+C log p is O(pg² L^{-(1−ν)(q'−q)})=o(g²), using Step(6),(9) in their real, same-history domain. No claim of new fixed-scale pole or absolute coefficient.

## 6. Last precise issues to audit

This derivation is materially stronger than applying Cauchy to a globally summed derivative: the η-hit row in the exact affine/window formula, normalized marginal and connected gas is explicit. The remaining checks before acceptance are (i) whether all actual #880-selected-history fine/noise row coefficients really carry the same running input β exactly (the stationary step might mix additional β-independent pieces that should remain unmarked); (ii) the old held/free version (12.6) under varying local window mean, including fixed source-tagged wave inverse rows, so all joined W contacts have the original separated support suppression; and (iii) actual Reset derivative labels after uniform Fourier W/G adjustment, especially any global projection not expressible as local add/subtract identity. No assertion a derivative of a general unknown locally fitted trajectory exists. Absolute raw +1/π² benchmark remains conditional on this full audit and previous local UV limiting estimates.

## Addendum: exact profile commutators in the six row families

November (10.9) writes fine base + noise − coarse base as six families only after adjointness cancellation; weighting individual families by f is not itself the physically weighted variation. This can be corrected explicitly, not hidden in Cauchy.

Use the notation of (10.7): X=(e,Y) the fine and noise vector, W=v⁰ the coarse bounded vector, M=M_R^{V̄}, N=N_R^{V̄}. Let F_f,F_c,F_n be diagonal profile multiplication at the fine/noise, coarse, and complement row roots (physical midpoint vs oriented initial root difference handled by the same first moment). The weighted six-family sum equals physically weighted fine/noise−output base PLUS

   C_f = ⟨W,(F_c M*−M*F_f)X⟩
        + ½⟨W,[M*F_f M−F_c M*M + N*F_n N−F_c N*N]W⟩.

Proof: retain the three linear terms of (10.9); the e⁰ coarse terms cancel at the same profile, leaving the first displayed commutator. The four auxiliary quadratic terms give precisely the second. Every bracketed matrix is a product containing one elementary profile difference on an actual M or N row, e.g. M*F_f−F_cM*. Keep the original path coefficient, row weight, all original selectors/clipping and recorded argument/branch windows. This identity holds for arbitrary real fields and fixed tags; it does not require commutator estimates on already-aggregated matrices.

Thus when introducing η with affine rows weighted at their own roots, add the **negative** of C_f as an additional derivative source in the negative action. The sign for the exponent is opposite the action. At uniform f=1 it vanishes identically. On protected regular short charts X,W=O(p t), and normalized derivatives retain this weak factor per curvature/noise by (11.8),(12.3). One ḃβ factor gives p g²; the commutator costs a_s/ρ̃_s times a fixed path/anchor moment paid by (10.17) original absolute row and column sums. Failed remote tests retain their necessary seed and long paths retain spare exponential rate, precisely as §4. The orientation-channel average is preserved by physical-midpoint profile; if row anchors differ use explicit midpoint-to-anchor difference, with distance bounded at fixed L for the direct pieces and included native path for transported rows. The full base tail and beta-scaled nonaffine C3/C4 atoms are simply differentiated at original roots, loop row untouched. This fixes the local profile localization of the exact square-completion identity itself.

The selected affine rows (10.15) are all fine or noise rows whose six-family expressions in (10.9) are explicitly **before multiplication by β**. Thus the running input coupling weight in §2 is exact for these rows; β-independent stationary loop terms do not enter A,j. The remaining technical audit is the output Reset label regrouping and held/free/source-word exact differentiation, not ambiguity about which affine β is used.
