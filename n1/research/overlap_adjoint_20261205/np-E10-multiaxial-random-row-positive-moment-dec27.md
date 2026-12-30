# Multiple separated axial and mass bilinears: exact random-row positivity bound and measured equation contacts

Signed independent derivation, OpenAI Dot GPT-6 /root/947_breaking_local, December 27, 2026. Research only, no grade. On the same exact fixed-d,s all-axis AP common massive-zero adjoint regulator, trivial center, same original vacuum, actual normalized bilinears and disjoint compact supports ℓ>0. Uses external #1012 exact proof de558f8f22bb2a9fc66af3b17f275a7d124ea5a7 at author head 67ec0602e5a341979aad423fad126708cc59370d; Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1)-(5), Square d9abbdc1ba3f43b8fa719d4d302433128f12b480, Retained 59e21bc5fe4d4585840a014a9160bcfbcc16b8d2 (1),(2), Squares 31f226116b807d4c9c47e16294f860d50a0b0911, Paired ab01574607e252b655977924dda45d43c00c6ace §§2–4, Variation 160edd862a88a456cf51389ea0c8aa5386b84e91 §§1–3. Prior pure mass and one-axial proofs are special cases.

## 1. A finite random-row identity (no physical randomness added)

For one color-summed opposite-chirality bilinear in source order write B=Σ_i b_i(f_i X)(g_i X), with f_i chirality +, g_i chirality −, fixed spin choices, i=site and color. The complex numbers b_i=site coefficient include a, the actual Z_N field matrix entry and deterministic profile; |b_i|≤C_δ M_mesh^{-1+δ}. Expand finite spin combinations linearly first. At equal site the two slots use the same color. Let R_i be independent real standard Gaussian numbers, solely a finite-dimensional algebraic averaging device. Set a_i=√|b_i|, d_i=b_i/a_i on nonzero entries, both zero when b_i=0, and
\[
 f_R=\sum_i a_i R_i f_i,\qquad g_R=\sum_i d_i R_i g_i.
\]
Then at each fixed link/history and any ordered additional word,
\[
 \mathbb E_R T_{(f_RX)(g_RX),I}=T_{B,I}.
\]
Independent R for different bilinears give the actual product in source order. These independent algebraic averages do not replace the single original gauge history, change its weight, or impose any normalization on the conditional Grassmann state.

Fix a pure-mass tuple M, use its signed paired ket Ψ_M from the previous one-axial proof, and let P^M, p^M denote its positive complete-pair readings and coefficient functional. They equal the original readings with those complete mass pairs inserted, respecting their signs. The preceding exact paired projection argument guarantees Retained (2) directly; alternatively Square can be applied to the original full list with each mass pair split across its two positive factors.

For extra paired rows collected in A outside this axial label, define p^M_A(W) to be ξ of the original ordered additional word W together with the signed complete pairs from A. Write P^M_A(f,g) for its reading with the two extra positive pairs of f,g. No normalization by p^M_A is intended. By Gaussian second moment, 
\[
\mathbb E_R P^M_A(f_R)=\sum_i |b_i| P^M_A(f_i),\quad
\mathbb E_R P^M_A(g_R)=\sum_i |b_i| P^M_A(g_i).
\]
The exact fourth-moment expansion is
\[
\boxed{\mathbb E_R P^M_A(f_R,g_R)=
\sum_{i,j}|b_i b_j|P^M_A(f_i,g_j)+p^M_A(B\bar B)+p^M_A(\widetilde B\overline{\widetilde B})}
\]
where bar on a bilinear means complex conjugate coefficients and replacement of both rows by partners in order, and
\[
\widetilde B=\sum_i \bar b_i(f_i X)(g_i' X),\qquad f_i'=\bar f_iJ_{spin},\quad g_i'=\bar g_iJ_{spin}.
\]

Sign check: the complete-pair expression is −p^M_A(f_R f_R' g_R g_R') since the chiralities differ. The (12)(34) Gaussian contraction gives the first sum. The (13)(24) contraction coefficient is b_i bar b_j, ordered f_i f_j' g_i g_j', which has one minus sign on reordering to the B·bar B product. The leading minus thus gives the plus in the formula. The (14)(23) contraction coefficient is bar b_i b_j, ordered f_i f_j' g_j g_i'. Moving g_i' left by two slots yields + (f_i g_i')(f_j' g_j). Since (g_j')'=−g_j, this is minus the product defining tilde B times its bar. The leading minus again gives plus. No other fourth moments occur; the formula includes the triple Wick multiplicity at equal sites. All preceding signs are complete source-order signs. The physical field-order phase is applied to the *whole* word once; absolute bounds are then unchanged. Other complete pairs A are even, so can be moved past these words without signs.

Both B and tilde B are opposite-chirality local color-singlet bilinears of the same axial span, with deterministic profiles possibly complex conjugated; their vacuum means at any site are exactly zero by the signed coordinate symmetry of #1012(1) and Matching §1. Indeed the antisymmetric spin matrices with only mixed Weyl blocks form the four-dimensional span of Cγμγ5. This argument uses only the span and reflection invariance, not an arbitrary new normalization; the bounds on coefficients remain those of Variation. The local positive pair bilinears in the first term have charge two and exact zero scalar/vacuum mean. This explicit recentering fact is essential: an arbitrary neutral bilinear with nonzero vacuum mean would require subtracting it and its partner before the estimate.

## 2. Arbitrary finite number r of separated axial fields: full-history TV M_mesh^{r+ε}

Let r axial and any finite number pure mass fields have pairwise separated physical supports. Additional boundedly many unscaled centered fixed coordinate insertions I are unrestricted in positions (these are included in the complete output color/partner lines and contracted at the end, as in Variation §2). Expand pure masses by spin/color/positions as before and absorb numerical coefficients into positive tuple measure ω(M); the exact physical signs only affect triangle inequality. Apply the preceding random factorization independently at each axial support. At fixed M,R, Retained(1),(2) on Ψ_M yields after Cauchy–Schwarz over the **joint** original dμ/Z, independent R, tuple ω:
\[
\frac1{\mathcal Z}\int\sum_M\omega(M)\mathbb E_R\|T^M_{\mathrm{random\ rows},I}\|d\mu
\le\sum_{A\ \mathrm{assignments}}\sqrt{\mathcal P(A)\mathcal P(A^c)},
\quad \mathcal P(A)=\frac1{\mathcal Z}\int\sum_M\omega(M)\mathbb E_R P_s^M(A)d\mu.
\]
A bounded fixed coordinate list can be included in output instead of assignments; the complete-color expansion has fixed size and no free site sum. The actual vector with r summed bilinears is bounded by this expression by linearity and triangle inequality. All applications at finite cutoff are integrable finite polynomials in R of bounded degree, although the number of microscopic coordinates grows with depth; exchanging the algebraic average and the finite sums/integrals is permitted.

Let n(A) count axial supports at which BOTH f_R and g_R are assigned to A. At any axial support, none assigned is empty, one assigned yields one same-charge count-two bilinear label of weight a up to subpowers, and both assigned yields by §1 a finite sum of TWO count-two local bilinear labels (either same-charge positive partners or centered opposite-chirality B,bar B or tilde B,bar tilde B). These are actual separated supports, not independent sampling. Pure mass tuple summation in each P^M contributes one same-charge count-two label at each mass support. Thus after averaging all independent R variables and summing M positions, signed connected induction is exactly Variation q≤4 locally at each physical support and Paired §§3–4 for connections across distinct supports. More detail:
* Each no-fixed single-support coefficient has per-root m_r^{-q/2}, q=2 or4, and linear growth factors at most one apart from C_j as in Variation (3); its q2 scalar vanishes by charge or is canceled by exact empty-output mean (zero here in the sum).
* At a sublist joining two distinct supports, keep all original descendant-position records incl scalar extraction; spend Paired (5)'s spare exponent exp(−c_ℓ m_r^{19/20}), paying all fixed-degree powers of L and the scalar root count. This does not assert any suppression from a label's own internal support.
* A fixed position probe changes root norm to summed, with no child multiplier. Root a forcing at that part; the actual recurrence has finitely many nonlinear vertices and linear intervals at each fixed degree. Allocate arbitrarily small losses over these intervals and scalar extraction steps as in Paired. No new q≤4 limit is drawn globally, only per isolated physical support; multi-support sublists have their geometric reserve. Output s fixed.
* Restored exponential scalar partition can include at most one genuine count-four scalar per both-assigned support and cannot repeat its labels. Such a q4 accumulated scalar costs at most M_mesh^{2+ε} by Variation (4). No q4 scalar comes from a split/empty axial label or any single mass support. All other exponents cost subpowers, including any fixed-label scalar.
Consequently, including signs and conjugations in the Wick expansion, each **positive** integrated P_s(A) satisfies
\[
\mathcal P(A)\le C_\epsilon M_\mathrm{mesh}^{2 n(A)+\epsilon}.
\]
This is signed integrated estimation of the positive companion, not a product of absolute averages of separate supports. Since n(A)+n(A^c)≤r, take square roots in the previous inequality to obtain the actual total variation estimate
\[
\boxed{\frac{1}{\mathcal Z}\int\|T_{B^{ax}_1\cdots B^{ax}_r\prod_j B^{mass}_j,I,s}\|d\mu\le C_{d,s,r,k,\ell,\epsilon} M_\mathrm{mesh}^{r+\epsilon}.}
\]
This includes arbitrary signed field coefficients and bounded measurable full-history spectators through their sup norm. The result has no dependence on axis external symmetry beyond the physical axial vacuum means, the paired occupation identities, and the original common-schedule higher fixed-order estimates.

## 3. Consequence for #1012 raw equation contacts

Retain only measured gauge variables and fixed-width equation rows, no ordinary rows or auxiliary gluino, as in #1012 Theorem 2. Expand exact polynomial shift (7) field by field; p_i=2 contributes exact R_i with physical normalization matrix, Γ left sign and common connector; p_i=1 fixes one residual spin coordinate at the equation endpoint, p_i=0 untouched. Denote by j the # p_i=1, even by total Grassmann parity, and r' the # untouched axial fields (p_i=0). When j=0, Graph(1) gives exactly the contact/product formula for that coefficient. For j≥2, all single endpoints lie at disjoint supports, so no cycles in Paths §2 with D_*=a^-1/20. Each weight a^{5/2−ε} and deletion count ≤C y^C D_*³/a gives 27/20 power per endpoint. At fixed tuple the remaining mass/axial word and fixed raw coordinates have full variation ≤a^{-r'−ε} by §2. Available paths are treated with polynomial-cost exact expansion and unused adjoint Haar mean as previously; no need for TV at preprojection along that unique stretch. Total residual therefore has the rigorous upper bound
\[
 C_\epsilon a^{(27/20)j-r'-\epsilon}.
\]
In particular all finite words with at most TWO axial fields and arbitrarily many masses have r'≤2 and j≥2, hence error O(a^{7/10−ε}) for every ε>0. This tends to zero. The exact leading formula of #1012 (5) thus holds for arbitrary k in this class with this error, **not** necessarily O(a). If the sharper log-window path estimate separately justified in #1012 is substituted, the rate becomes a^{3j/2-r'−ε}, but even at j=2,r'=2 this is only a^{1−ε}. No O(a) rate is claimed. Every mass R_i→0 and every axial R_i has the original finite nonzero normalization in (11), and all ordinary surviving marginal words have the selected Graph/Products/Limits convergence. Hence limiting microscopic-vs-retained contact differences are exactly the same finite subset expansion, retaining all simultaneous separated axial contacts and no spurious mass renormalization.

The general per-assignment sufficient condition is r'<27j/20. Thus all words with three axial labels and at most one mass also converge by the same proof: j≥2 forces at least one axial hit, so r'≤2. With arbitrary mass count and ≥3 axial, two mass-only singles can leave every axial untouched; exponent 2.7−r' need not be positive. This is the **actual** limit of this counting+TV method, not a counterexample to the desired joint limit. A different relative estimate after integration, stronger endpoint counting or control of several untouched neutral fields would be needed. No claim arbitrary k axial+ordinary, overlaps, shrinking widths, unrestricted auxiliary spin/source variations, arbitrary higher physical composites, or complete E10.2/E13.2 gates. No grade or repository changes.