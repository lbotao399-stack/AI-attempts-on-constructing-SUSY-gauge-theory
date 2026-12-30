# Independent native-Dot audit: uniform translated-box product control

Operator Renko6626. Independently assigned native Dot reviewer, same
model family, not cross-family scientific or external human review.
Owner PR #1639 Step17→18 / support for Issue #1655. No Codex, remote
write, edits to candidate proofs, or scientific score changes.

## Verdict

**PASS, scoped conditional theorem.** The previously explicit joint
`UniformCompactControl` for the constructed compact distribution can
now be supplied from a genuine *product-profile* uniform bound on
arbitrary independently translated physical boxes. This is quantitative
and shows the prior hU on joint-localized tests need not be a separate
physical supplier. It does not prove the product bound for raw or
corrected physical sources. In particular source Limits §5 concerns
original scalar-subtracted physical expectations, not automatically
connected-corrected expectations. Further old→new transfer work
is separate.

Pinned actual owner Paper.Target blob
3eae9ed00cd7d846fecfd394bc818743f6308a6a (latest target docstring-only
967fa99dc901bf0d66349b641fde1156cf62364c verified earlier).
Pinned source Limits blob 6cb1cb6755310124994ad9b99596bf95b2c66336,
§5 and its Fourier/summability conclusion; examined original directly.
Source Translations blob 5f988c639db34254db83b538ce41e709b3d2a66e.
Previous joint-source-realization and joint-density-port proofs
were independently reviewed; current isolated replay imports their
exact review .oleans under the actual owner Lean 4.32.0 / Mathlib
81a5d257c8e410db227a6665ed08f64fea08e997. No new code from external
donors or new physical estimate assumed hidden in a theorem.

## 1. Actual scale, support and independent translates

`UniformTranslatedProductBound F` supplies m(k,a),C(k,a)≥0 **before**
universal v:Configuration k and tuple f:Fin k→JointTest1, with
each factor's *topological* support inside |x0μ−v_jμ|≤8 for all μ.
Thus side 16 fixed physical boxes, not a requirement that all
positions live in one box or translate together. The centres themselves
may diverge in arbitrary independent directions; order/constant
may depend on k and the actual ordered labels but not on the centres.
The norm bound is exactly C·∏jet_m(f_j), including repeated labels, tests
with collisions, and empty rank. This matches the **kind** of product
uniformity in Limits §5, which states p translates of a fixed cube of
side b and independence of the translates. The abstract F is still
the exact chosen coefficient family, not established to be the physical
one by this statement alone.

The actual pointWordCLE/liftFlat from prior verified physical
realization uses fixed s=1/16. `movedFlat v g` is genuine
Schwartz CLM with value g(s(x0−v)), pullback of every 4D unit outer
closed cube [-1/2,1/2]^4 yielding exactly the physical side16
box (±8 in each coordinate). This is proved via support preimage and
includes boundary; crucially the Fourier modes need the **outer**
cube, not just radius-two inner support. Ordinary translation leaves
unweighted jets unchanged and the physical linear scale costs only
the same fixed finite-order operator norm. No claim of covariance of
the physical source under separate translations: `movedMulti F`
evaluates F on each independently moved actual factor in its fixed
position. The shift affects source values but not bound constants.

Actual Step16Prep.Partition.partitionBump definition inspected: product
over coordinates of hat(x_q−n_q), center translationCenter k n with
independent 4-vector per word slot. Prior theorem
`partitionBump_tsupport_subset_ball` gives the real compact closed
ball radius 2 in Configuration, whose sup-of-Euclidean norm bounds
each coordinate by 2. Localize multiplication inherits this support
via tsupport_mul_subset_left. Centering `centerFlat v f` has actual
value f(e_s^-1 y+v); uncenter g(x)=g(e_s(x−v)). Exact inverse identity
uses both sign and linear equivalence. For local support radius 2,
all flat |y_q|≤1/8 (within required ≤1/4 middle cube), strict margin
for the old Fourier expansion. ShiftedCube(v) is true affine image
of the compact outer closed cube; all uncentred modes/partial sums
topological supports contained in that **same** compact set at fixed v.
No extrapolation to cutoff supports when the hypothesis fails.

The block factorization `uncenterMode_product` uses the precise
finProdFinEquiv(μ,j)=μ*k+j layout and scaledFlat_block;
each factor uses that slot's own centre. All pullback point factors
are actual compact Schwartz functions and lift_movedOne exactly
equals movedFlat. Unweighted joint jet under arbitrary translation
by the configuration vector −v is controlled by prior
iteratedFDeriv_comp_sub; then flattenTest_jet costs
(max(1,||e_s^-1||))^r (actual Euclidean-vs-sup linear
operator norm, not an isometry assumption).

## 2. Uniform Fourier constants and exact source identification

movedMulti_boxBound first chooses C_flat=C_phys·D^k with
D=(max(1,||pointWordCLE(s)||))^m from fixed m and s, then proves the
same BoxProductBound for all v. This is genuine uniformity because
physical hU is applied to independently moved factors in the
specified side16 boxes, no simultaneous translation assumption.

`uniformKernel_bound` is a necessary strengthening of previous
existential boxKernel_bound: choose mode constant D_m from
mode_jet_growth depending only on fixed cube and m *before quantifying W*,
A=C_flat·D_m^k then B=A·(2·2^{4k}). The prior frequency bound
radius(block)≤radius(n) gives |W(blockMode_n)|≤A(1+radius)^km.
Combining with original cubeCoeff estimate at
r=k*m+4*k+2 yields A*jetMax_r*(1+radius)^-(4k+2), summable by exact
prior LatticeWeight theorem. This is uniform over **all** W with the
same order/constant, not extracting different existential B(v).
The hW proof used to define boxKernel enters only proof of its
summability and not changing its evaluated series. Any zero constants,
empty mode interactions, or repeated profiles are safe; k=0 handled
directly later.

`compactKernel_center_series` verifies equality to the already
constructed physical compact map, rather than creating a second
unidentified local evaluation. On each transported actual mode,
compactKernel_product gives exact F(productList with those compact
factors)=movedMulti evaluation, no physical translation invariance
assumed or changes to field order. On all finite Fourier sums,
linearity and exact physicalPartial_eq give same finite coefficient
series. UncenterFlat is continuous Schwartz CLM, uniform jet-to-weighted
Schwartz convergence prior theorem and exact inverse yield convergence
to actual compact target f. Both target and all approximations have
tsupport inside one fixed shiftedCube v. The prior local compact
distribution bound supplies continuity on that set: apply it to
fn−f whose support contained in same compact; jet tends to zero
and squeeze. Local m(v),C(v) appear ONLY to identify the limit at fixed
v. Equality of limits uses absolute convergence of the independently
centred box series and finite-sum correspondence; no global uniform
bound is used in this uniqueness proof, avoiding circularity.
Final uniform estimate subsequently uses B fixed over all W, so local
constants from the uniqueness argument do not enter B.

## 3. Localized uniform receiver and realized hierarchy

In `uniform_localized_bound`, for k>0 choose m=hU.order k a, C_flat,
B uniform Fourier bound, r=k*m+4*k+2, Q=(max(1,||e_s^-1||))^r
**before** all n,f,M. Actual g=localize k n f has radius-two support
at v=translationCenter k n. Given bound M for all actual derivatives of
partitionBump*f through r, unweighted jointJet_r(g)≤M via exact
localize_apply and seminorm_le_bound; no hidden derivative product
estimate needed from caller. Then
||compactKernel(g)||=||boxKernel(W_v,centerFlat v g)||
≤B·jetMax_r(centerFlat v g)≤B Q·jointJet_r(g)≤B Q M.
All constants independent of n, f, M, and v. Rank 0 uses true
compactKernelZero F: F([]) times actual local test evaluation at the unique
point; r=0 and B=|F([])|. No assumed vacuum normalization.

`uniformControl` chooses r,B from this result to give exactly old
UniformCompactControl on the existing constructed compactKernel.
`uniformHierarchy` calls same prior realizedHierarchy and actual
Step16 tempered extension, then uniformHierarchy_word proves exact
agreement on actual **compactWord** (not on arbitrary all-Schwartz words
of algebraic F). Thus the formerly extra independent global joint
bound is now proved from the product bound. SourceLocalBounds and
ProfileLinear remain explicitly required for compactKernel construction;
this packet does not derive arbitrary-compact SourceLocalBounds
from uniform side16 product bounds. It does not assert new physical
translation covariance or full physical source convergence.

## 4. Actual source scope and adversarial distinction

Limits §5 states uniform displaced-box estimate for pure physical
fields under the **original scalar subtractions** of Products, with
possible auxiliary-grid origin dependence. It explicitly treats
arbitrary coincident-product translations, other source families and
independently renormalized field identifications as separate questions;
no uniform-in-word-degree assertion. The corrected connected-prescription
F must separately inherit the same independently translated product bound.
The present formal theorem accepts any F satisfying these physical
suppliers, so is valid for old or corrected if respective hypotheses
are actually proved. It is incorrect to claim all physical bounds for
the corrected S' are now automatic solely from §5.

Illustrative exact analytic distinction: on compact smooth two-point
tests, let F(f,g)=∫∫ exp(x−y) f(x)g(y) dxdy (take one real coordinate;
other coordinates compact bumps). It is unchanged under common
translation and has a uniform estimate when both supports stay
in the same translated fixed cube. For fixed nonnegative smooth bump
pair supported in independently translated boxes with centres L and 0,
it grows like exp(L) while individual unweighted jets do not change.
This also prevents a continuous tempered extension from the compact
functional, because fixed-degree weighted Schwartz seminorms of
translates grow only polynomially. It demonstrates why common
translation covariance or uniformity does not furnish independent
translated-box product control. This is a scope example, **not a
counterexample** to the packet or the intended physical result.

## Independent exact finite tests

`check_uniform_translation.py` uses Fraction arithmetic with
independent large positive/negative centres, fixed s=1/16, actual
finProdFinEquiv component order, squared sup-of-Euclidean norms, exact
side16 and radius-two support geometry. Product mode test uses exact
piecewise plateau surrogate (not proof of smoothness) and exact phase
arguments modulo 1, no floating complex exponential; polynomial
derivative chain checks are exact finite scalar analogues.
Regression: 650 centre/inverse/local radius, 650 outer boxes,
3900 position blocks, 1300 cutoff amplitude/phase products,
1300 squared norm inequalities, 1120 derivative scaling identities
and 336 weighted Fourier exponent equalities. Eight mutation checks
distinguish simultaneous instead of independent centers, translation
sign, missing scale, inverse norm sup/Euclidean confusion, using inner
width for outer cutoff, omitted inverse derivative loss, simultaneous
translation-only bound, omitted dimensional frequency penalty.
All tests finite sanity checks, not proofs of analytic topology or
actual physical uniform bounds.

## Final lock and replay

All three locked modules compiled afresh in isolated replay-oleans using
exact prior independently rebuilt joint-source-realization/density imports
and pinned owner project. All 8 final package manifest entries and
the prior source/dependency manifests matched. Verified the source hashes
again after final lock; same bytes as independent replay. Audit.lean's
**40 distinct** named declarations exactly match independent audit output,
all using only propext, Classical.choice, Quot.sound. No sorryAx or
additional axiom. Logs: dependency-verification.log, independent-replay.log,
axiom-replay.log, exact-regression.log. Review SHA manifest excludes binaries.
No edits to original locked sources.
