# Native fine-start effective GW regulator and mixed-boundary trajectory localization

Dec27 UTC. Signed Dot finite-jet lane. Research-only proof reduction for fixed selected low O/Fdual profile shape. Does not yet establish full perturbative lattice universality or actual fixed-profile NLO. Pins: Occupied Words §1(2), §2 at Dec24 (input main16b2975e, original measure 1fd51842e); Stationary history 2aed01970a66f66d323d33ed362d1e66aabe5280 §§1–2 and Occupied stationary be6db9289afcec35ad04616a858153b785a437dd §1; Spin history 74bd292239c35addb62e0774ca61a0914f78a452 §§2–4; Integrand 2d7533f6e81eb64d8a9b608248764072445d4367 §§1–2; common Integration/Step 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §§1–4, especially (6),(9),(10); Columns 0af3494e8e99bbc22130965f8848da43fbe0af50 §4(9)–(10); complete ShortDistance common schedule (input a8f4b441, file overlap_schedule_short_distance_dec26.md) Lemma1, Theorem2 (11), Lemma5 (27). Use the actual same four-axis AP/trivial center microscopic history and exact selected low functional. No different physical regulator is asserted.

## 1. Exact gauge-local modified GW fermion action at an auxiliary fine start

At any fine start t in the actual stationary history, the prescribed reference vector is
```
v_t=e^{-I_t(U_*)} (∧B_t) Ψ_{P_t},    B_t=1+C_t,
C_t=(1−P_t) G_t P_t,
```
with curvature-order-one/two graph rows G_t and quadratic local scalar I_t. The weak good chart has U_*=U, repairs inactive; the actual full auxiliary density retains its original repaired extension on other branches. The real gauge fields, signed winding and quaternionic structure are unchanged.

The occupied subspace of B_t P_t has orthogonal projector
```
\widetilde P_t=B_t P_t [P_t B_t†B_t P_t]^{-1}_{P_t} P_t B_t†,
P_t B_t†B_t P_t=1_{P_t}+C_t†C_t.
```
Because C maps P_t to its complement, no linear Gram term occurs. On the good chart C_t is small in the exponential row norm, and the Gram inverse has a locally convergent Neumann expansion with all fixed derivatives and a spare positive length rate (at fixed smoothing index). The displaced subspace is quaternionic and gauge covariant. Its paired normalized wedge satisfies
```
(∧B_t) Ψ_{P_t} = exp(½Tr_{P_t}log(1+C_t†C_t)) Ψ_{\widetilde P_t}.
```
This is the polar normalized paired basis, with positive determinant. No orientation choice or inverse of the physical massless operator is used in this equality.

Occupied Words §1(2), proven §2 for every quaternionic projection (including all ranks and singularities), applies to \widetilde P_t. Its charge form is C_charge=−J_spin Γ and
```
D_t=P_+\widetilde P_t+P_−(1−\widetilde P_t)
   =[1+Γ(2\widetilde P_t−1)]/2.
```
It gives the exact plus-bra scalar Pf(C_charge D_t) in its fixed ordered Majorana measure and the full source polynomial with the known centered contact. Thus at E_t=K_t=0 the weak-chart auxiliary gauge measure is **exactly**
```
exp(−S_t−I_t+½Tr_{P_t}log(1+C_t†C_t)) Pf(C_charge D_t) dHaar,
```
up to a field-independent scalar. There is no extraction of a physical inverse or replacement by a free determinant. The Gram log is an ordinary gauge-invariant local scalar trace; its connected kernel expansion has the same positive exponential rate and arbitrary fixed derivative bounds. It begins at curvature degree two. The original unscaled stationary gauge loop and classical curvature paths remain in S_t. In particular the auxiliary fine-start regulator has a genuine local modified GW Majorana action and local scalar gauge action in perturbation theory. For the gauge-born O/Fdual two-mark problem the empty word of Words(2) already suffices; if axial or spin labels are invoked, the complete centered/uncentered polynomial there retains the contact.

## 2. Uniform free denominator and low-momentum structure

At flat links C_t=0. Spin history §2 (1),(3)–(5), §3(6) gives the actual P_{t,N}(p) from the cumulative filters, not a fictitious one-width replacement. It is analytic periodic on a strip of positive width fixed at the smoothing index, with P(0)=P_−, ∂_μP(0)=iΓγ_μ/2, graph v(p)=2p/|p|²+O(C_j) as p→0. On the complement of a small ball the actual graph v is uniformly bounded by the nonprincipal alias sum and principal denominator estimate. The graph has the flat Clifford structure, so the squared cosine principal angle in each pair is (1+|v|²)^−1. Applying the block formula of Occupied Words §2 gives
```
D_t†(p)D_t(p) = (1+|v(p)|²)^−1 I,
D_t†D_t ≥ c_j \hat p² I,   D_t(p)=i γ·p/2+O(|p|²).
```
Here \hat p²=4Σ sin²(p_μ/2), compact torus. The only zero is at p=0, and these bounds are uniform in accumulated width, finer depth and other finer ratios by the actual Bands proposition. The physical kinetic convention is 2D_t/a_t, so the free slope is canonical. No removed modes or inverse on a charged component enters the local vertex proof.

Actual P(U) is constructed by the transported free Fourier involution and a binomial inverse square root on the curvature collar; Integrand §2 gives its grouped bounded extension with derivatives. Stationary G_t,I_t and gauge rows have uniform exponential rates at the fixed smoothing index by Stationary history Theorem and §§1–2. The displaced projector expression adds products of analytic local matrices and the Gram inverse, so all fixed gauge vertex derivatives have the same summability with a finite decrease of rate. Fourier kernels are analytic periodic at fixed index, smooth as every dimensionless external momentum tends to zero. Under physical installation U=exp(a_t g A_phys), exact site gauge covariance and D_t slope fix the continuum linear A vertex; any covariant C_t insertion starts in a curvature, hence has at least continuum dimension two and is irrelevant in 2D_t/a_t's low Taylor. Higher link expansion order enters ordinary local vertex power counting; no new relevant mass since GW massless chiral structure. The classical gauge metric, cubic/quartic stationary actions require their own exact soft-gauge Hessian and gauge-covariance verification for the Reisz program (not derived from spin alone). The scalar I_t, Gram log and unscaled stationary gauge loop are retained as local finite gauge counterterms; their finite kinetic effect cannot be deleted diagramwise. The local weak-chart gauge fixing uses the exact Haar chart and Faddeev–Popov determinant, not a global Gribov gauge.

This addresses the key obstacle of an allegedly unconventional occupied-state reference at t: in perturbation theory at E_t=K_t=0 it is a conventional gauge-covariant, doubler-free modified overlap action with local gauge scalar. It does not show that the entire actual arbitrary incoming E_t is a Gaussian Majorana action.

## 3. Existence of the proof-only trajectory with the same terminal measured coupling

Fix the same full stationary rows, predictors, tests, actual schedule and c_s centers for s≤t as on the given original finite N history. For the auxiliary start at t use E_t'=K_t'=0; this is strictly within the balls of common Step §1 and all required short zero tests. No change to actual cutoff N's measure or fitted history is made. In the auxiliary proof integral only, solve its actual induced wave and coupling conditions, with identical terminal β'_0=β_0=x+δ.

The fixed point from Step §4 applies: perform every trial update on the same polydisks about the same c_s for s≤t, with trial β_{s+1}. Startup at t is zero and therefore admitted. All steps have the uniform output bound |Δ_s|≤d_s=(log x_s)^{1/100}/S_s, regardless of admitted input, and preserve the short zero arrays. The same inequalities (9) and contraction for Φ_δ in (10) hold with the sum only up to t. The original stationary center recursion is unchanged on those indices, even though its projection P_{s,N} and rows depend on the earlier eliminated fine history. Thus there is an exact auxiliary fitted trajectory under the same β0, using actual fixed equations and positive chart bounds. This is not a fit of physical β0 or a new selected vacuum.

The sharper regular bound ||E_s||≤g_s² Q_s, g_s=x_s^{-1/2}, Q_s=exp[(1+loglog x_s)^{3/2}] after constants/delay, holds uniformly in the originally admitted complex trial band for both histories: Step §2 (6) gives new g² polynomial in b with no S power, plus p g³, and the normalized inherited contraction is bounded below 1/4. The fixed-order constants/exponents ≤(1+loglog x_s)^{1/10} under Step §1(3), so (1+b_s)^{C'_j} lies beneath Q_s after delay. p_s=x_s^{o(1)} absorbs the g³ remainder. The actual original startup bound below (6) is o(g²), and the auxiliary startup is zero. Neighboring x,Q ratios converge to one at large s under the admitted schedule. Geometric summation proves the stronger bound; the same argument on finite common-label complex lines gives Cauchy estimates. K_s and K'_s retain their exponentially small value-hit bounds on actual assigned supports.

## 4. Two-input sensitivity and a mixed-boundary exponential localization

Use e_s=||E_s−E'_s||+||K_s−K'_s|| with the proper old norm for each and D_s=|β_s−β'_s|. At fixed trial β, the normalized map is Lipschitz ≤θ<1/4 in the regular difference as proved in the prior strong grade4 note §§11–13 using exact Wave/Reset pre-ratio constants and Inherited (1). For input K difference, every occurrence carries an original required seed/flag product. The fixed-label one-hit product telescoping in Components §5 has an exponential flag gain and at worst the inverse allowed w_s norm. Output exceptional family is holomorphic on admitted complex lines, uniformly bounded by exp(−c_j S_s²); Cauchy on a line in the interior w_s ball gives its sensitivity to E,K at most C_j exp(−c'_j S_s²)/w_s. For input K→regular or Δ use the same one-hit actual seed product, not a bare absolute bound. This step requires common zero-extended labels and actual flags, which are precisely the fixed-predicate comparison of Reset §4/Components §5. Real predicates are not differentiated. Any finite auxiliary K variation lives on the union original flagged support; no separate new choices. These gains can be included in θ after delay. If this rare-to-regular one-hit assertion is not available for the complete actual regrouping, it is an explicit remaining hypothesis of the localization theorem.

At fixed E,K in the admitted interior strong envelope, Cauchy in β at radius r_{s+1}=x_{s+1}/(1+log x_{s+1})^{30} (common Step §4) bounds ∂_β normalized regular map by A_s=C g_s^4 Q_s(1+log x_s)^{30}, and scalar increment derivative by C_s=C d_s/r_{s+1}. Output K derivative is again superalgebraic. Increase Q_s harmlessly by a fixed factor or a smaller power of loglog if needed to cover predeclared constants; it remains ≪S_s. The scalar shift read dependence on normalized input difference is at most B_s=C x_s Q_s/S_s², by actual Wave/Reset linear t_s^{-2} reads and bounded normalization maps, and the exponentially rare K response. The finite constants are covered by Q_s. These smooth envelopes satisfy
```
B_s nondecreasing,  B_{s+1}/B_s→1,
sup_{large-delay s} A_s B_{s+1} →0,
C_s→0.
```
In fact A_sB_{s+1}≤g_s² Q_s² (1+log x_s)^{30}/S_s²→0. The delays at early fixed stages can increase x as in the original common construction. If a finitely many early constant exception remains, absorb its fixed factors into the exponential localization prefactor (or use a finite weighted block there). No assumption that a growing product of stage constants stays bounded.

The actual backward scalar relation is β_s=β_{s+1}+m_s−Δ_s; m_s is identical in the two histories. Consequently
```
e_s ≤ θ e_{s+1}+ A_s D_{s+1},
(1−C_s) D_{s+1} ≤ D_s+B_s e_{s+1}.
```
The second is the **forward** estimate using the common lower boundary D_0=0; no accidental reversed inequality. The fine boundary is e_t≤C g_t² Q_t, because E'_t=K'_t=0 and K_t is exponentially rare; D_t is not prescribed. These are mixed, not two forward initial conditions.

Weight by 2^{t−s}: \widehat e_s=2^{t−s}e_s, \widehat D_s=2^{t−s}D_s. Then
```
\widehat e_s≤2θ \widehat e_{s+1}+2 A_s B_{s+1}(\widehat D_{s+1}/B_{s+1}),
\widehat D_{s+1}/B_{s+1} ≤ [(1+C_s' )/2](B_s/B_{s+1})(\widehat D_s/B_s)
                         + (1+C_s') B_s/B_{s+1} \widehat e_{s+1},
C_s'=O(C_s).
```
Taking sup norms over finite t, the second forward recurrence with D_0=0 yields \mathcal D≤C\mathcal E, fixed C (say 4 after delay). The first backward recurrence with top e_t gives \mathcal E≤e_t+[2 sup A_s B_{s+1}/(1−2θ)]\mathcal D. Delay until the resulting coefficient ≤1/2. Thus
```
e_s≤2 e_t 2^{−(t−s)},   D_s≤C B_s e_t 2^{−(t−s)}.       (L)
```
This exponential localization uses *same terminal β0* and exact auxiliary fitted trajectory, avoiding a merely common scalar δβ approximation. In particular D_t≤C Q_t²/S_t²=o(1), and differences at any observation window a fixed C log x steps below t beat every predetermined finite power of g by choosing C. Comparing wave fits with actual fixed-point Lipschitz gives h_s²|z_s−z_s'| bounded by the same e,D forcing, using the actual W test at that step. No wave is assigned by hand.

## 5. Consequences for a fixed observation scale and what still must be shown

For a fixed q with long plateau margins, choose t≥q+K log x_q. This fits inside an interior plateau after appropriate delay and long plateaus; for a varying family use the original admissible schedule choices or a further permitted auxiliary reblocking preserving the same selected low isometry, not a new state. Columns (9) compares ordered normalized source columns through weight four: after scaling its top inverse, the difference of columns with identical full readings has principal gain C_j/L and lower-weight triangular gain C_j L^{-9/10}. A different unmarked per-step map adds a forcing from local e_s,D_s/r_s after the same scaled inverse. On admitted input lines Cauchy with w_s and r_s gives a crude bound C_j(e_s/w_s+D_s/r_s); it is enough, since (L) makes this exponentially small with depth from t. The two normalized columns start at t with the bounded actual old/source list (possible finite top difference); their descendants have the same prescribed full read at each step. Weighted triangular induction gives exponential localization of this normalized source comparison at observation q, with the usual finite pre-ratio constants absorbed by Columns (10). For linked pair scalar transport use the actual separated high-cover gain (ShortDistance Lemma1(b)) for s much finer than q and actual one-hit difference of pair recurrence; then difference at the meaningful middle window is suppressed by (L) and column localization. This is a claim about fixed q's scaled full profile norm and scalar, not uniform equivalence of all high fields or bare source factors.

IR and state: ShortDistance common schedule Lemma1(c) gives actual total-root bound |A_s(I)|_1+|W_s(I)|_1≤P_q^C M_{s,q}^{−29/10} for every fixed separated list below q. Theorem2 (11) transfers its extracted scalars to the chosen reflected physical state with error P_q^C M_{0,q}^{−14/5}. Thus coarse scalar descendants and actual physical residual below a scale s0=q−K' log x_q are o(g_q⁴) by choosing K' and using the original whole-profile bounds. No mass gap, chosen high auxiliary center, or RP of the fine-start auxiliary regulator is needed for this physical-side statement. To identify its retained finite weak-degree scalar with conventional *full* perturbative graphs, one must still compare the coarse-cut scalar extraction with a flat or massive block Gaussian terminal completion and control its soft subgraphs in the same finite coefficient norms (or otherwise complete the conventional continuum IR proof). The low-tail actual theorem alone does not bound arbitrary new terminal measures; the companion 945 lane is proving the block IR condition. Likewise upper finite start on the same common history uses Short Lemma5(27) / Columns (9), not a new bare unselected physical state.

Once the linked fixed-degree conventional regulator comparison is established, local hard subgraphs can differ from canonical continuum only by the finite coupling/field changes and local composite counterterms. For exclusive selfdual T2 gauge O and pseudoscalar Fdual after exact physical low quotient, scalar source rescaling cancels in each same-profile dilation ratio; axial divergence mixing must be compared in the same physical AB/source line rather than removed by a global-index argument. Contacts vanish on separated reflected profiles. Ordinary analytic coupling shift cancels in the **combined** weak4 dilation coefficient because its order-g² shape sum is zero. The already audited canonical benchmark then predicts, for equal log-distance means, actual log H_top(λr)/H_top(r) at order g⁴ equals 15 C_A²/(256π⁴) g⁴ log λ (SU2 15/(64π⁴)); this is an explicit conditional target, not proved by (L) alone. A fixed thin common isotropic positive-time profile can force |L_Q−L_O|<5/24 (945 audit), hence nonzero canonical coefficient; equal means not assumed automatically. Proving the fixed-profile actual linked ratio remains the stationary hard/soft matching problem, no all-power or flat conclusion.

Signed Dot finite-jet lane.


## 6. Independent audit and exact incoming exceptional sensitivity

945 independently ACCEPTS §§1–4 as conditional global auxiliary localization: displaced paired Pfaffian/Gram identity, actual common Step(6) stronger regular bound, fixed point Step(9),(10) same centers with zero auxiliary start, mixed D_0 forward direction, monotone B_s and weighted bounds. Its outstanding K→regular one-hit condition can be addressed directly in original Integration fixed-order packet b02b1e… §3 item2 (K held-value only), §3 seed product estimate (lines399–415 in extracted copy), and §4 (7) tree estimate and restored exclusions (lines569–627). The seed product rate there explicitly holds even for derivatives of integrated *regular* terms; every incoming K retains its original predicates and touches the required seed product (Components §3). In a common-list difference, distinguish one K occurrence and rescale its value majorant to the ordinary allowed input size (or ε_* in the two tree sums), restore ||δK||/w once. Bound every other occurrence at its original admissible size and same masks. The distinguished K still forces its actual seed product; increase that seed weight once at fixed positive fraction of the available rate before the tree sums and restore exp(−c'_j S²) at the end, whether output is regular or flagged. This uses exactly the existing seed gain including regular derivatives, not an unsupported inference from small output K alone. Hence regular response is ≤p exp(−c'_j S²)||δK||/w, and Δ,wave/short read maps only cost their fixed pre-ratio factors and t^{-2} in Δ. The output exception sensitivity also follows directly from its uniform holomorphic bound and Cauchy on the interior input ball. No differentiation of an incoming flag coefficient or hard predicate occurs.

The ShortDistance Theorem2 (11) selected-state statement in §5 applies first to the common mixed functional and its countable profile data. Transfer to an ordinary center fibre requires that this particular countable fixed profile/dilation list lie in the jointly good selected fibre set, or the already established two-cluster concentration theorem apply there. It is **not** an arbitrary fibre-wise inequality inferred from mixed reflection positivity, nor may an already chosen fibre be silently reselected. 944math's prior conull transfer is being checked on the exact requested profile list. This limits any eventual same-q actual NLO to the mixed selected low functional and those jointly good fibres until that check is done.
