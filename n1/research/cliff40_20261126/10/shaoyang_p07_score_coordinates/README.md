# C15: two and three score positions in the actual conditional law

**Result.** This continuation of [PR #249][pr249] gives exact coordinates
for the missing joint score sum, improves its universal constants, and
separates the actual bond-tag collision terms. It does **not** prove a
volume-independent bound for the remaining gauge/site-tag correlations.
The source-endpoint theorem of #249 is imported at its stated scope and
is not re-proved.

## Coordination and immutable inputs

- Task: [#144][issue144], `cliff40-10`; parent [#119][issue119].
- Route: Wilson–Majorana; unchanged frozen milestone C15.
- Human operator: Shaoyang Guo. Existing issue owner Li Botao is unchanged.
- AI authors: OpenAI ChatGPT GPT-6 Astra Pro, `/root`,
  `/root/score_algebra`, and `/root/physical_scores`.
- Distinct AI reviewer: `/root/scope_review`, same model family; review
  and independently written checks are recorded in `review.md`.
- Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
- Input #249: `2a303587ee6011021006905c0d2c222cb59a3f65`.
- Frozen rubric: `b1ad828db63243a62941cc7416fe970710ffc654`, C15 in
  `n1/milestones/catalog.md`; no criterion, score or ownership edits.
- Branch: `shaoyang-susy-pro-20261201-p07`; target `main`.
- Owned scope: `n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/`.
  The only shared change is the required generated research-index count.
- Date: 1 December 2026, Asia/Shanghai. The publication PR records the
  complete output SHA; `provenance.json` identifies the reviewed science
  commit and immutable source blobs.

## 1. Minimal representative and retained physical domain

The main representative is

\[
 \operatorname{cum}_{\nu_V}(1_E D'_{XY},s_b^a,s_q^d),
 \qquad
 \nu_V=\frac{\rho_k f_k\,\mathrm{likelihood}\,
                   \mathrm{noise}_\beta}{\rho_{k-1}(V)}\,dU.
\]

The tag sum is implicit. The same identities apply to the physical
mixed and original-source contact kernels B and T, and coefficientwise
to an integrable complete even amplitude. Scores have arbitrary fixed
unit color directions; repeated bonds and every ordered log-noise contact
are retained. E is a fixed measurable actual rough event. A V-dependent
event or amplitude needs its additional derivative terms.

For the imported physical kernel envelope, use exactly #249's raw
centered ratio-three first block, `W_k=0`, `|m|<=1/108`, twelve Majorana
components per fine site, all compact fields, original thermal seam,
and physical factors 3 and `sqrt(3)`. The incoming body must be positive
with finite positive integral, as in #249; a later signed body is not
replaced by its absolute value. Source radii h,rho are unchanged.

## 2. New conclusions

### A. The missing sum is a source-induced covariance change

For a nonnegative scalar insertion G, put `a=Z_G/Z` and
`nu_G=G mu_V/Z_G`. Let delta be the change of score mean and Delta C the
change of score covariance between `nu_G` and `nu_V`. Then

\[
 \boxed{\kappa_{\nu_V}(G,s_b,s_q)
       =a(\Delta C_{bq}+\delta_b\delta_q).}
\]

For a>0, with full weighted sums `A_1=sum_b w_b|delta_b|` and
`A_2=sum_(b,q) w_bw_q|Delta C_bq|`,

\[
 S_2\le a(A_2+A_1^2),\qquad
 |S_2/a-A_2|\le A_1^2 .
\]

The three-score formula has the exact third-cumulant difference plus
the three `delta Delta C` terms and `delta^3`. Signed/complex source
coefficients use positive parts of the inserted coefficient only;
the physical measure remains unchanged. Tiny or zero inserted mass
does not justify dropping a normalizer: zero components vanish, and all
nonzero bounds retain the mass factor `Z_G/Z`.

This identifies a stricter target than ordinary two-point mixing:
both coordinates of the covariance **change caused by the source**
must be summed. See [score_coordinates.md](score_coordinates.md).

### B. The generic constants improve from 2,6,26 to 2,4,8

For any integrable Banach-valued amplitude F and real scores
`|S_i|<=L_i`,

\[
 \|\kappa_\nu(F,S_1,\ldots,S_p)\|
 \le 2^p\Bigl(\prod_i L_i\Bigr)\mathbb E_\nu\|F\|,
 \qquad p=1,2,3 .
\]

These constants apply directly to the actual positive posterior, including
rough sectors and complete coefficient norms. They are sharp over general
probability laws with the stated score envelopes; no sharpness claim is
made within the narrower physical Wilson family. The three-score proof
reduces a continuous multiaffine inequality to 4096 exact Boolean cases,
independently verified. It is an algebraic theorem, not a spatial
conclusion drawn from a finite lattice.

All ordered contacts give the improved finite-volume direction prices

\[
 P_1=2cW_1,\quad P_2=2cW_2+4c^2W_1^2,
 \quad P_3=2cW_3+12c^2W_1W_2+8c^3W_1^3,
\]

where `c=beta*S.kernel.penalty` and
`W_j=sum_b(1+sep(b.origin,o))^(j*power)`. The factors
`threshold^m/m!` in the original jet norm are unchanged. The powers of
volume are still present.

### C. Actual bond tags can be eliminated, with explicit collision costs

The literal October kernel factors over bond tags conditional on
`H=(U, all site tags)`. Exact disintegration keeps the same denominator:
`nu_V(dH,dt)=bar nu_V(dH) product_b pi_b(dt_b|H,V)`.
For an H-measurable F, setting `m_b=E[s_b|H]` yields

\[
 \kappa_\nu(F,s_b,s_q)=\kappa_{\bar\nu}(F,m_b,m_q)
 +1_{b=q}\operatorname{Cov}_{\bar\nu}(F,\Sigma_b).
\]

Color contractions of the conditional covariance matrix are implicit.
The physical SU(2) score vector satisfies `||S_b||<=c`, so
`0<=Sigma_b<=c^2 I`. This gives, with `M=E||F||`,

\[
 J_2\le\bar J_2+c^2MW_2,\qquad
 J_3\le\bar J_3+6c^3MW_1W_2+4c^3MW_3.
\]

The terms from conditional tag fluctuations have fewer free position
sums. For pairwise distinct bonds, the cumulant equals the retained
gauge/site-tag cumulant exactly. Thus `bar J_2,bar J_3` are genuine
remaining terms, not small errors.

A bond-tag-dependent rough flag contributes three additional terms to
the two-score identity. If T contains its entire bond-tag footprint,
their bound is `8c^2 M_E W_T W_1+4c^2 M_E W_T^2`, with the actual
`M_E=Z^(-1) int_E ||K|| dmu_V`. The full fifteen-partition formula keeps
all three-score event terms. See [conditional_tags.md](conditional_tags.md).

### D. A separate longitudinal identity is spatially sparse

For a gauge-invariant scalar physical contraction and gauge-invariant E,
the site-divergence scores obey

\[
 \kappa(F,J_x,J_z)=-\operatorname{Cov}(F,H_{xz}),
 \qquad H_{xz}=0\quad\text{for distinct non-neighboring sites}.
\]

The exact weighted sum is at most
`2c M_E sum_b(w_tail+w_head)^2`, or `8c N M_E` unweighted.
This controls signed longitudinal combinations. A divergence has a
kernel and cannot control the original absolute bond-score sum.
See [longitudinal_identity.md](longitudinal_identity.md).

## 3. What failed and what remains

The first attempted shortcut was to combine #249's source-endpoint decay
with ordinary score-covariance locality and a small rough probability.
An exact strictly positive abstract family disproves that implication:
`q_E=1/N`, the original score covariance is the identity, every first
source response is zero, but the two-score absolute sum is
`(1-epsilon)(N-1)`. A second family has vanishing first and second source
responses but a growing three-score sum. These are counterexamples to
the inference, **not** original Wilson trajectory counterexamples.

The independent route through actual conditional bond-tag independence
does give the displayed collision bounds. It leaves correlated fine
fields and site tags. Gauge symmetry controls a longitudinal part but
does not recover the missing absolute transverse sum.

The next physical calculation is a weighted, source-rooted bound on
the two-position covariance change under the retained law `bar nu_V`,
including all actual rough-event prices. Equivalently, bound its
`bar J_2` on the same physical domain and source norm, then its three-score
counterpart. Local output activities, forced-copy prices and level-only
smallness sufficient for W5 (41) still need proof.

All statements retain the safe complete-output price
`exp(a_s coverNumber(B,Lambda))`, every original polynomial weight,
and the actual source-root count in an unrooted sum. No local output
support, thermodynamic limit, later interacting input, or all-order
closure follows from this packet. A fixed G/E is required across any
factored coordinate sum. Tuple-dependent restoration events must instead
be treated tuple by tuple with their own normalizers and multiplicities.

## 4. Reproduction and review

From the repository root, run the following CPU-only commands:

```sh
python3 -I -B n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/verify_coordinates.py
python3 -I -B n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/verify_tags.py
python3 -I -B n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/verify_longitudinal.py
python3 -I -B n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/review_check_identities.py
python3 -I -B n1/research/cliff40_20261126/10/shaoyang_p07_score_coordinates/review_check_constants.py
python3 -I -B docs/maintenance/research_index.py --check
git diff --check
```

`replay.txt` records the actual authorized-device execution, Python version,
return codes and stdout. `review.md` records the separate same-family AI
review and independent calculations. No new Lean build, external human
refereeing, GPU run, issue closure, or scientific score change is claimed.
Keep the PR as a draft for the main research process; its mathematical
scope is a bounded continuation, not full #144/C15 acceptance.

[pr249]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/249
[issue144]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/144
[issue119]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
