# A cubic near-reference remainder for the actual bare source exponent

Task: [#143](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/143), cliff40-09; Wilson–Majorana, C15 (unchanged). Human operator: Renko6626. Author: OpenAI ChatGPT Dot; separate analytic scope review and exact algebra checks by independently tasked same-family AI reviewers. Main input: `fbff43738c1be9307ca4ab90b6ad1d73aeedc163`. Output only under `n1/research/cliff40_20261126/09/`.

## Result and precise scope

We provide a polynomial, gauge-covariant near-field reference subtraction with a cubic small-field remainder, including every retained/fine linear-source quadratic and mixed contact at the first bare, direct odd-ratio block. The actual tagged conditional body, normalization and source numerator remain unchanged. A concrete new smallness estimate applies before conditional integration; it is not the missing complete postintegration chart identity of #144 equation (2).

Inputs (pinned, no claim that an open PR is an already merged premise):

- `a901387556ac578738baa8c5e0c5360bcc865656`, W5 conditional-measure packet, `operator/open_covariance_supplier.md`, (1), (6)--(13), (19)--(21), `odd_ratio_and_complex_tube.md`, (7), (10), (14)--(20), and `body_gauge/normalized_conditional_gauge_derivatives.md`, (3)--(13).
- `8014eea95b68db9e201be6f1b2e8929e86e68a15`, W5 `gauge/complete_grassmann_cluster_bounds.md`, (2)--(7), (12)--(15), (41).
- `0e175ed47901ee45e0e6d9fbf9d54a6476915191`, #144 `10/README.md`, (2)--(4) and CONTINUE.
- October archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, YM/RG/Masks.lean (Healthy, inspected, UsesFinal, Regular, dirBound), YM/RG/History.lean (Rep.exponent, Rep.eval, Lawful), YM/RG/Block.lean (likelihood, prediction, noise), YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/{Reach,Intake,Issue}.lean (Emblems.choices, Intake, Target.Invoices).

No alteration of the ratio, thermal seam, mass window, source normalization, field count, gauge body, criterion or score. In particular, this does not prove later effective gaps, nonlinear incoming W, arbitrary composite-source transport, or compact forced-sector prices.

## 1. Actual near word and a local tree gauge

Use the direct odd ratio L >= 3 and |m| <= gamma = 2/[L^3(L^2-1)], T = 1 - gamma L_op/100, with rho = 1 - gamma^2/400. Let B >= 2L, each fine period >= 100(B+1), s = floor((2B+1)/(4L)), d_B = 12(2Ls)^4, as in the open-word supplier. Denote the physical threshold t and direction power q, order r. Take a near word A = (gamma/100) P_a T^ell P_b, 0 <= ell < s. There are at most 81 choices of b per (a,ell); all fine links read, including endpoint Q paths, are in the s-cell collar Z_a (the actual n=0 propagation statement in the pinned supplier §3). Enlarge to the entire native B-ball Y_a centered at o_a; its lifted rectangular coordinates exist by the period condition.

Use a fixed ordered-coordinate path rooted at o_a for each x in Y_a. Each path lies in Y_a and has length <= 4B. Use the adjoint transports g_x to tree-gauge all oriented links in Y_a, writing them as U_tilde(e). Thermal signs are **not** part of g_x: retain the original fixed spin seam in T. The tree-gauged residual link is a root-based lasso of length at most D=8B+1. Its loop fills by transposing adjacent coordinate steps and cancelling inverse steps, with at most D^2 plaquettes entirely in Y_a: choose the monotone coordinate paths, so the commuting steps remain in the rectangular coordinate hull between root and endpoints. For a real configuration Healthy(t,Y_a), every plaquette involved has fundamental chord <= t. For SU(2) the adjoint chord is <= 2 times the fundamental chord (conjugation on matrices and triangle inequality). Compact transports have norm one. Telescoping the plaquette product proves

    ||U_tilde(e)-I|| <= 2 D^2 t.                                         (1)

This uses the intrinsic plaquette condition, not closeness of the original links to identity or any global gauge fixing. On the torus it uses only the contractible lifted collar, so arbitrary holonomy is allowed.

## 2. A simultaneous ordered-mark polydisc

For j>=1 original ordered fine directions satisfying dirBound(o_a), write the complex link germ using the original order, exp(z_j ad A_j)...exp(z_1 ad A_1) U. Restrict each |z_i| <= 1/j. All edges actually read have ||A_i(e)|| <= t(1+B)^q. Set u=t(1+B)^q. The total relative adjoint increment norm per link, including reverse orientation, is controlled by exp(2u). Along the full lasso path, telescoping the product about its real compact value gives a deviation <= exp(2 D u)-1. Assume 2 D u <= 1/2. Then this is <= 4 D u. The rooted transport g_x(z) and its algebraic inverse each have norm <= exp(2 D u) < 2.

Define

    K = 2 D^2 + 4 D (1+B)^q,
    R = gamma/(32 L K t).

Uniformly on the polydisc above and every real Healthy(t,Y_a),

    ||Delta_e(z)|| := ||U_tilde(e,z)-I|| <= K t.                            (2)

Require R >= 2, equivalently Kt <= gamma/(64L). The original Cauchy ordered derivative formula is respected: the mixed derivative once in each parameter is the original ordered left derivative. No hard flag is differentiated.

## 3. Polynomial interpolation and exact subtraction

For each oriented link in Y_a use the auxiliary matrix

    U_e(w,z) = I + w Delta_e(z).                                          (3)

Outside the ball assign the identity (in the lifted tree-gauge coordinates), retaining the original thermal seam everywhere. All polynomial matrix words of this near term are unchanged by the exterior assignment. Here w is an *algebraic* auxiliary interpolation, not a physical gauge configuration. At arbitrary w the two orientations are interpolated separately using their actual oriented endpoints; their transpose relation holds since the complex adjoint transports at the endpoints are orthogonal and transpose is linear. In general they are NOT inverses for intermediate w. Substituting an inverse at intermediate w would change the Taylor subtraction.

For |w| <= R the oriented error from the identity is at most gamma/(32L). The proof of odd-ratio (14)--(20) applies also to these auxiliary matrices, because it only uses the norm difference of oriented hopping and path products and the analytic transpose of Q. Explicitly,
    ||L_op(w,z)-L_op(0,z)|| <= 8 epsilon + (1+epsilon)^(4(L-1))-1 <= 8L epsilon <= gamma/4.
At the identity (with the actual spin seam and signed mass), the pinned accretivity estimate gives ||T(0)|| <= 1-gamma^2/200. Hence ||T(w,z)|| <= rho and ||Q(w,z)||,||Q(w,z)^T|| <= 2. Endpoint transport factors g_x(z), g_x(z)^(-1) remain outside the w interpolation.

Apply (3) to the complete near word in (12) of the open-word supplier:
    E = (L/2) chi^T C_c Q A Q^T chi
         + sqrt(L) eta^T A Q^T chi
         - (1/2) eta^T A C_f^(-1) eta.
This expression uses the original F=I fine linear-source family and original retained fields. On the tree gauge express the same fields at the root via the actual endpoint transports, then undo those transports coefficientwise. The charge matrices act on spin and commute with the color transformations. This is exactly covariant at w=1; each coefficient in w is equivariant under the root frame change, since Delta transforms by the common root conjugation. The complete joint Grassmann polynomial, with the sources transforming as stipulated, is gauge invariant. The scalar coordinate coefficients need not be gauge invariant.

Write the entire polynomial E(w,z) as sum_{k>=0} w^k E_k(z); polynomial degree is finite at fixed word. Define the low reference P=E_0+E_1+E_2 and remainder H=E(1)-P. The local bare -L chi^T C_c chi/2 remains in the reference separately. This is an exact equality of all coefficients; no projection of source terms or modification of the physical operator is involved. Its globally defined unmasked representative is polynomial in the original links and tree transports (using inverse on the physical group), hence cylindrical, Borel and analytically differentiable including at Healthy boundary. It is not necessary to define a branch of a logarithm of a link.

Let h and rho_* be the original retained radius and supremum of the fine source radii as in (13), and put

    M_ell = (4 gamma d_B^2/100) rho^ell
            [2 L h^2 + 2 sqrt(L) h rho_* + (1/2) rho_*^2].

The factor four pays two endpoint dressings of norm <=2. The remaining components, signs and matrix-entry counts are exactly (13). The uniform bound on **each canonical coefficient** on the whole (w,z) polydisc is its corresponding matrix-entry bound; summing those bounds with the physical radius weights gives M_ell. This ordering controls coefficient sum outside the field/direction supremum.

Cauchy in w yields sum of weighted suprema of coefficients of E_k <= M_ell R^(-k). Thus for all z in the marked polydisc,

    |H|_(h,rho) <= 2 M_ell R^(-3)
                = 2 M_ell (32 L K/gamma)^3 t^3.                          (4)

The constant follows from sum_{k>=3} x^k <= 2 x^3 at 0<=x<=1/2. On every ordered j-mark derivative the same coefficientwise bound costs j^j by Cauchy at |z_i|=1/j (j=0 costs one). Therefore the original W5 weighted ordered jet norm is bounded by the right side of (4) times

    J_r = 1 + sum_{j=1}^r j^j/j!.

This proves a genuine cubic near-field remainder price, rather than the finite but non-small near bound (21) of the prior supplier. The low Taylor terms are NOT claimed to fit the canonical path/extracted-coupling class; they are retained exactly and need further matching.

## 4. Masks, actual reads and a non-small rough price

Use the fixed payload support Y_a. The exact decomposition of the remainder exponential is

    exp(H) = 1 + 1_Healthy(Y_a)(exp(H)-1)
               + 1_notHealthy(Y_a)(exp(H)-1).

The masked activities are not differentiated. Their unmasked germs are those just proved. Original flag reads enlarge to inspected(Y_a) (Masks.lean flags_agree, UsesFinal.allReads), contained in the (B+1)-ball with the same root. Use this entire enlarged support to book physical reads in any subsequent chart, rather than silently taking the smaller support. It is contained in a connected cover by centers in {-1,0,1}^4, so coverNumber <= 81. In the near flag-free root norm the cover is <=1. For any chosen support exponent a>=0 including the separately reserved slack, a conservative near Healthy Hit bound for the **linear remainder family** is

    (2B+3)^4 * 81 * s * exp(81 a)
       * 2 M_0 (32 L K/gamma)^3 t^3 * J_r.                               (5)

There are at most (2B+3)^4 distinct centers at distance <=B+1 from a hit site, and <=81*s words per root; the s sum may be improved by retaining rho^ell. For the exponentiated atom use exp(b)-1 with b the complete local jet budget before the cover weight (submultiplicativity); when b<=1, exp(b)-1<=2b. This costs at most twice (5) on that explicit additional smallness condition. For fixed L,q,r,a and bounded h,rho_*, B polynomial in log(beta) and t=beta^(-1/2+o(1)), the bound is beta^(-3/2+o(1)), smaller than beta^(-11/10), but the actual varying calendar and reserves still must be checked. This is a conditional late-entry comparison, not a claim about the actual calendar.

On the rough domain ||Delta_e(0)||<=2. On the same ordered mark polydisc it is <=3 under the smallness conditions in §2. Use R_0=gamma/(96L), not gamma/(64L), for Cauchy in w, so the oriented perturbation is still <=gamma/(32L). The three low coefficients cost <=M_ell(1+R_0^-1+R_0^-2) in the common marked germ. The original E at w=1 is bounded by M_ell using the pinned all-compact germ: the condition Kt<=gamma/(64L) implies 2u<gamma/(64L), within its mark tube. Consequently the rough remainder has coefficientwise jet majorant

    M_ell (2+R_0^-1+R_0^-2) J_r.                                        (6)

This is a finite local forced multiplier, NOT a warning probability. The original joint fixed-Gaussian catastrophe bound, forced-restoration/payment and any extra tag flags must pay it. It cannot be turned into a product of marginal physical warning probabilities. The worst-case compact bound is not small.

## 5. Mixed coarse score: exact tagged identity and local pinned price

Keep the actual tagged law with weight rho_k(U) f_k(U) likelihood(U,tags) noise_beta(prediction(U,tags),V); its scalar denominator is its integral and tag sum. Nothing in §§1--4 changes this body. The physical source exponent is the sum of the unchanged far open words, the local bare term, and all near P+H. For this bare Gaussian linear-source family its integrated normalized source polynomial is exactly the integral of their exponentials under this same tagged law. Each low reference factor is retained with its exact opposite subtraction in H. This identity is before the October chart integration and does not assert a gas factorization after correlated integration.

For any one coarse bond b, set P_b=prediction(U,tags)_b, D_b=V_b P_b^-1 in the defining SU(2) representation. The true noise logarithmic ratio for ordered coarse chart parameters is
    L_b(z) = (beta penalty/2) tr[(exp(z_j A_j)...exp(z_1 A_1)-I) D_b].
The Haar normalizer, unmodified body and branch weights are unchanged. Actual coarse score is first derivative at zero. The source's Emblems.choices gives its original prediction/tag read footprint (the two site tags, bond tag and parent-distance predReach+1 neighborhood); include all of it and V_b, along with the complete enlarged fine support of H. Products with a fixed local overlapping score footprint have that union support, not just fermion endpoints.

For one specified real direction with ||A_b||<=a_b, trace A_b=0 and a true pin condition ||D_b-I||<=d give

    |S_b| <= beta penalty * a_b * min(1,d).

The first alternative is the general compact bound, the second follows by subtracting the identity inside the trace. The pin condition must be established on the actual tagged chart used by Target, not inferred from fine Healthy alone. If that condition supplies d<=W t (or an explicitly related threshold), the zeroth ordered-jet mixed payload H S_b is bounded by (4) times beta penalty a_b Wt. If the coarse direction bound is itself O(t poly(B)) at fixed L and W, this is O(beta t^5 poly(B)) rather than O(beta t^4 poly(B)); at the preceding fixed-parameter late-entry scaling it retains a cubic power of g. This is a pointwise local mixed-insertion price, not a statement that distant insertions are already connected.

All higher mixed score contacts can be retained in the coefficient majorant without changing the order of matrix factors. For formal absolute mark variables define u_b=sum_i |z_i| ||A_i||. Expansion in each original mark, triangle inequality and trace A_i=0 give coefficientwise

    |L_b(z)| <= beta penalty [(exp(u_b)-1-u_b) + d (exp(u_b)-1)].

(The absolute symbol here means the nonnegative Taylor majorant, not only a bound on its value.) In the first term the linear coefficients vanish; every higher monomial is dominated by its product coefficient in exp(u_b). For the full multiplicative marked noise factor exp(L_b)-1, exponentiate this nonnegative majorant and subtract one. This keeps nonlinear same-activity ordered contacts, rather than multiplying independent first scores. The rough chart has d<=2 (or use the original compact bound without subtraction). Its restoration requires the actual joint warning invoices.

For the finite family of one Schur/source word and one ordered score, define Z(v,z) as the same actual tagged partition integral with factors exp(vE) and exp(sum_b L_b(z)) inserted. The ratio Z(v,z)/Z(0,z) uses the actual perturbed scalar denominator; equivalently the connected response is extracted from log Z(v,z)-log Z(0,z). Differentiating once in v at v=0 gives the actual marked expectation, and then coarse derivatives at z=0 give the normalized connected response (including denominator derivatives). Dividing only by Z(0,0) and differentiating the ratio would instead give raw moments. Each coefficient, insertion and hard flag remains in the **preconditional** payload with its genuine fixed reads.

## 6. What stops the remaining physical supplier

This partial packet advances the near reference price (5) and mixed local score price, but does not establish:

1. Exact near-low P transfer to the allowed scalar/covariant reference and extraction on the *actual* chart (including the low pure transport term, all low coefficients and the physical compensator). They need their full prices.
2. A source-covariant extension of October scalar GaugeInvariant/Regular and all chart allocation identities with actual fermion tensor/source coefficient supports. Gauge averaging a bare open coordinate coefficient would erase its charged transformation; joint spurion covariance alone does not establish scalar Regular.
3. Rep.Lawful and Intake for the actual rho_k f_k on one unchanged reference with the correct calendar/thermal symmetry, full non-small near matching and **interacting** body/source tails. Intake.ready, received, cap, exponent, height, sizes and window must all be verified. Target.Invoices.data, acquired and vapors still require one and the same actual normalized allocation, bag/farLog/raiseAir/Pack prices, and the correlated joint Gaussian catastrophe statement with restored flags. (6) is a local multiplier only.
4. The resulting exact source-stable postintegration compatible gas in #144 (2), including fixed supports and original conflict relation; the local product of payloads is not that identity. In particular no disconnected pair is declared connected by fiat. Once established with the marked Hit budgets (3)--(4), #144's theorem supplies connected summation and normalized response. Neither preconditional open-word locality nor this improved near price alone supplies it.
5. Complete generated nonlinear interactions, other original composite sources, effective next-input gaps, and subsequent scales.

No milestone score adjustment, no C15 claim, and no cutoff-uniform claim for a bare fixed-ratio statement. Next falsifiable target: match the actual low Taylor terms and complete source-tensor allocation in one centered October chart, preserving the original pin/tag flags and the conditional denominator, then price one full Schur/score marked activity against #144 (3).

## 7. Exact checks and review

- `python3 -I -B verify_affine_subtraction.py`: SymPy 1.14.0 exact 36-generator toy endpoint-paired C-compatible kernel; checks all 630 independent quadratic coefficients, all three source blocks, coefficientwise frame covariance and a negative control for replacing interpolated reverse orientation by matrix inverse.
- `python3 -I -B verify_berezin_signs.py`: direct Grassmann bitmask multiplication and Berezin integration of an independent two-component Gaussian fixture; all retained, mixed, contact and saturated coefficients agree with original physical signs. Negative controls invert the mixed and contact signs, separately. Neither toy is a simulation or proof of the full physical chart.
- `NearTail.lean` compiles using Lean 4.36.0 / Mathlib v4.36.0, `lake env lean NearTail.lean` in an isolated project with the indicated imports. `#print axioms` for both scalar majorant lemmas prints propext, Classical.choice, Quot.sound only. Formal scope is the finite scalar geometric majorant underlying (4), not the Cauchy/operator/geometry proof or October-library integration. October's pinned library uses Lean 4.32.0; no new build of that library claimed.

Separate AI mathematical scope review: OpenAI ChatGPT Dot independently tasked analytic reviewer checked the actual W2/open-word and Masks declarations; accepted the conditional cubic argument and required the rough complex Cauchy radius corrected from gamma/(64L) to gamma/(96L), because complex Delta can exceed two. The reviewer also checked the final support Hit and score bounds and clarified the actual perturbed denominator Z(0,z) in the mixed response. Separate exact-algebra reviewer executed both independent symbolic/rational fixtures. These are distinct-context internal AI reviews, not external human peer review. No claim is made that either reviewed the full unresolved physical supplier.
