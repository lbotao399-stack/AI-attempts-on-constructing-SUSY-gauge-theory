# Independent native-Dot audit: construct actual joint source from product coefficients

Operator Renko6626. Separate native Dot reviewer, same model family,
not external human or cross-family scientific review. Owner PR #1639
Step17→18, supporting Issue #1655. Local-only read/replay and exact
regressions, no Codex, remote writes, candidate proof edits, or score changes.

## Verdict

**PASS, conditional physical source realization.** This packet really
constructs the canonical field-labeled linear functional on all arbitrary
compact joint tests from ordered one-point product coefficients F under
separate multilinearity and local product-jet estimates, with a quantitative
bound on each fixed joint compact support. It realizes a full continuous
Schwartz hierarchy under the explicit additional uniform localized bound.
It then supplies the constructed corrected hierarchy (not a previously
assumed S' with physical matching) to the compact product RP receiver.
These are constructive analytical steps and a meaningful reduction in
assumed structure, not proofs of those physical source estimates, original
RP, or final SYM construction.

Pinned owner Paper.Target imported blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a,
latest 967fa99dc901bf0d66349b641fde1156cf62364c docstring-only comparison
verified in earlier review. Source Translations
5f988c639db34254db83b538ce41e709b3d2a66e, Reflection
beb174559c379ad9e4ffc9b8e89671e49aeee1ba and Limits
6cb1cb6755310124994ad9b99596bf95b2c66336. Prior exact Step16 Fourier
dependencies reviewed in joint-density-port-review; unconditional physical
ProductDensity reviewed there. Step16 compact carrier/extension checked
against actual Step16Prep.Partition and Step16CompactBinding. No new
donor kernel theorem assumed, no source copied from the unported 4.19 donor.

## 1. Literal physical labels, profiles, support and local constants

PhysicalMultilinear's `ofFn_update_slot`/labelList_update provide the exact
single list position varying (prefix/suffix remain fixed) even with repeated
labels. `physicalMulti` is a Mathlib complex MultilinearMap on
Fin k→JointTest 1, equivalent to the earlier ProfileLinear at those actual
slots. No quotient by permutations or deduplication or conjugation of
scalar coefficients. `pointWordCLE` composes actual Fin1 equivalence with
the verified common scaledPoint; `liftFlat` is continuous linear Schwartz
pullback. For nonzero s, physicalOuter is the exact inverse image of the
**full** closed unit flat cube under pointWordCLE, compact by homeomorphism.
Each actual mode factor supported in that full cube pulls back into
physicalOuter. This matters: supporting the product source bound only on
the inner middle box would not cover Fourier partial expansions.

The chain-rule estimate on unweighted order-m jet through order m costs
(max(1,||L||))^m with L actual scaled pointWord CLE. The proof uses
norm of continuous multilinear derivative composition; n≤m and
max≥1. The product of k jet estimates yields precisely one scale factor
per slot, (max(1,||L||)^m)^k, times C. FixedWordBound is for the exact label
list and ALL profiles whose topological supports lie in the chosen compact
K; it is not just a bound along one translated tuple. Input
SourceLocalBounds requires per-K/label m,C (nonnegative), not global
uniform m,C. None of these physical suppliers is assumed to arise simply
because F is a symbolic function on lists.

## 2. Flat box Fourier synthesis and actual product agreement

- BoxTest d is the actual Schwartz submodule with tsupport in the
  closed middle cube |x_i|≤1/4. Positive flat dimension d=4k, k>0;
  all these tests compact and inside strict open cube. The prior
  Fourier coefficient integration-by-parts estimate
  `cubeCoeff_bound_compact` with all rank-r derivatives yields
  |c_n(f)|≤jetMax(d,r,f)/(radius(n)+1)^r. Its max of order-zero and
  derivative control divided by π^r is ≤ this jet supremum; π>1.
  The modes are actual cutoff Fourier profiles of the same Step16 source.
- BoxProductBound on the full closed outer cube plus the proved bound
  for each 4D cutoff-mode jet implies
  |W(blockMode_n)|≤ A(1+radius(n))^{k m}, A=C B^k.
  The inequality radius(each block)≤radius(n) is exact. Take
  r=k m+4k+2, multiply the two bounds and cancel the common k m
  exponent. The remaining weight is actual prior lattice weight
  (1+radius(n))^{-(4k+2)}, summable, with `tsum_weight_le` bound
  2·2^{4k}. Thus absolute convergence and a linear kernel K(f) defined
  by the ordinary Fourier coefficient series are justified; no
  summation presupposing convergence, missing dimension penalty, or
  assumed joint continuous distribution. Linearity from linear
  integral coefficients and absolutely summable series. Its local bound
  has derivative order r, constant A·(2·2^{4k}), valid for all box tests.
- BlockFubini explicitly verifies coordinate map for finProdFinEquiv
  `(mu,j)↦mu*k+j`, both directions, measurable reindexing, product
  measure equality by coordinate rectangles. Fourier phase factors by
  blocks. Product coefficient factorization is an identity of the
  **test-space Fourier transform only**, not factorization of W
  or interacting vacuum expectations. No missing physical scaling
  Jacobian: coefficients are computed in the chosen flat unit box
  and W evaluates precisely pulled-back physical tests; the measure
  manipulation here is coordinate permutation in that flat box.
- ProductAgreement carefully keeps expanded profiles in the larger
  closed cube and original factor profiles in the inner cube.
  Locally bounded W is continuous along the accompanying Schwartz
  nets using true finite multilinear expansion in all subsets:
  for a nonempty difference mask at least one factor jet tends to
  zero, the rest bounded via seminorm continuity. No global
  continuity outside the support domain used. The rectangular
  frequency sets from a common finite one-point frequency set are
  cofinal in **all** joint finite subsets: union *all* blocks of
  each frequency tuple. Finite rectangle sums match W on each
  separately Fourier-expanded factor by multilinearity, Fubini
  and exact block mode eval, with multiplicities and signs retained.
  Absolute convergence of joint series, cofinality and actual
  factor convergence permit uniqueness of the limit, hence
  `boxKernel_product`. Critically, product agreement is a theorem
  rather than a premise renamed to be the intended kernel theorem.

## 3. Scale compatibility and compact distribution

PhysicalLocal moves joint tests via exact e_s^-1 into BoxTest; a test
with each physical support coordinate in `pointBox s` satisfies
this property. Every compact joint support fits with strict margin,
using s=1/(8(|B|+1)) where B bounds its actual physical norm, so no
use of boundary-flat tests at the far box edge. For factor product,
flatten each factor by the inverse scale and lift back exactly:
liftFlat_flattenFactor = liftOne. `physicalKernel_product` evaluates
F on the unchanged ordered `productList a g`, not a relabeling.
Its continuity in the induced local submodule Schwartz topology
follows earlier boxKernel jet bound and continuous pullback.

CommonBox takes U=pointOpen s∩pointOpen t with both strict open
supports, chooses one compact smooth crop per projected compact
joint support (real smooth bump 1 there, topological support inside
U). Multiplying joint tests by the product of these cutoffs is the
earlier continuous Schwartz crop, fixes the target, and maps
unrestricted compact products into CommonProducts with each
one-factor tsupport in U. Uses **unconditional** actual ProductDensity
from port, not a new density assumption. Both physical box spaces
contain every such product and their span, by product support
containment in closed pointBox; repeated/coincident positions allowed.
The two local linear evaluations agree on each generator because F
is the same source, and hence on their finite span. A sequence in that
span converges in Schwartz topology to target in the intersection
submodule; continuity and uniqueness of limits give agreement of
arbitrary locally chosen bounds/scales. The strict cross-box overlap
condition is genuine; this does not assert agreement on arbitrary tests
when neither scale fits.

CompactRealization chooses a strict box for each compact test, but
`compactValue_local` proves witness/scale independence. For f+g choose
one scale fitting union of both supports; both local values and their
sum on that same scale produce exact additivity, and scalar
multiplication's support is contained in f support. All compact
joint profiles therefore receive a genuine linear map. Rank 0
handled separately: compactKernelZero is F([]) times evaluation at
the unique Configuration0 point; on empty product=1 its value equals
F([]), not normalization to 1 unless required physical F([])=1.
For a finite compact factor family, one box fits union of their
factor supports, even if product vanishes or cancellation occurs.
All product representations yield same compact kernel value because
the constructed joint map is linear.

CompactBounds additionally proves local distribution estimate on every
fixed arbitrary compact joint K: choose one common strict scale for K
and a fixed local data witness at this scale and label list. r and B
chosen **before all** f with tsupport f⊆K. Exact inverse scaledFlat
operator norm contributes (max(1,||e_s^-1||))^r via Fréchet composition;
no isometry assumption. Thus ||compactKernel f||≤B' jointJet(k,r,f)
uniform for all compact joint tests within that K, including nonfactor
tests, and rank0 has order 0 and bound |F([])|. K may be empty.
The estimate does not assert uniformity across unrelated translated K,
which would require a separate physical bound.

## 4. Canonical hierarchy realization and corrected product RP

HierarchyRealization unliftOne/liftOne inverse exact; for a compact
tagged word w use position-indexed nth factor, preserve labels,
`productList_factors w=w` not an unordered multiset. Actual prior
`profile_product` gives exact joint tensor value; pi of compact
individual supports compact and contains support of product, retaining
contacts/collisions. `compactKernel_word` exactly F(w).

UniformCompactControl explicitly asks, for every k and field label
array, constants/order independent of all translated partition indices
n and global Schwartz tests f, bounding compactKernel on the actual
localized test `partitionBump k n * f` by M for its derivatives
through that order. This is precisely Step16CompactData.localized and
the premise of Step16Prep.Partition.extendCompactLimit, whose explicit
partition and weighted sum produce continuous linear Schwartz maps
and exact agreement on all compact tests. Thus realizedData uses the
new compactKernel as L, not an arbitrary S' and does not infer the
uniform bound from fixed-support local estimates. Without hU,
temperedness is not established. Even mere global-algebraic separate
linearity on test lists cannot force global continuity from local
bounds: already compact scalar tests can be paired with a rapidly
growing smooth weight, locally bounded on each compact set but not
uniform on translates. Such a compact functional can be extended
algebraically to all Schwartz tests without becoming tempered.
This is a scope illustration, not a counterexample to the packet.

With hU realizedHierarchy is genuinely constructed, and
realized_word_eval matches F on **compactWord only**. Uniqueness
among continuous canonical hierarchies matching all these compact
products comes from literal ProductSet, exact product binding,
unconditional density and closed kernel of difference of CLMs.
This identifies the unique continuous realization but does not
equate arbitrary noncompact coefficients of the input list algebra
to its extension.

CorrectedConsumer sets F to connectedCorrected(a0, wordEval S)
(literal actual connected-cell correction); hF, hB for that actual
coefficient family and hU for its constructed kernel are explicit
inputs. The old S is fixed and the same compact averaged finite record
s supplies old normalized coefficients, diagonal/reflection of finite
D and common volume limit. The constructed hS' match is supplied by
realized_word_eval, eliminating the previous free S'/matching premise.
The old physical full Gram PSD remains, but there is no assumption
of corrected PSD. The theorem's output is **compact tagged
product-profile** NNKernel, not arbitrary full corrected joint PSD
asserted by this wrapper. Further existing density / half-core transfer
can be connected; do not report its use as already proven by this
wrapper. No prebuilt S' assumed or noncompact covariance inferred.

## Remaining physical source obligations

Actual D/Z finite record and source identification, local product
jet bounds and uniform bound for all translated joint-localized
boxes, true finite diagonal/physical reflection and original PSD,
and real translation covariance and common cutoff-then-volume limits
remain necessary. The hF/hB for actual connectedCorrected may be
derivable from earlier honest source data plus polynomial/integral
linearity/estimates, but remain explicit in the composite theorem
reviewed here. Nothing in these proofs establishes finite marked
source prescriptions or an actual physical normalization if not
already in the source coefficient F. Scope strictly does not upgrade
the project scientific ledger or claim a complete SYM result.

## Independent finite symbolic regressions

`check_joint_realization.py` uses exact Gaussian rational arithmetic.
Finite one-dimensional 4-point DFT per position tests coefficient
Fubini, rectangular expansion, coupled (nonproduct) multilinear source,
and matching on arbitrary finite joint tests. Independent block index
tests use actual four-coordinate flatten formula. Finite grid
compatibility tests use two overlapping strict point boxes and exact
coordinate crops, finite support linear combinations. All finite
analogues only, not claims of continuous Fourier/integration proof
or physical estimates. The final log checks 680 DFT coefficient
factors, 512 rectangles, 32 product and 32 arbitrary joint matches,
96 multilinearity, 32 product norm, 2520 cofinal containment,
7560 block reindexes, 560 strict-scale inverses, 4000 crop cells,
40 common-box linearity, and 32 weighted shell cases. Eight explicit
mutants killed: wrong phase, omitted Fourier normalization, dropping a
coupled source term, wrong label/position order, conjugate vs linear
profile, diagonal instead of rectangular frequencies, normalized
vacuum by fiat, and assuming a global constant from one local box.

## 5. Final added FullCorrectionReceiver (full joint correction)

The preceding discussion described the compact-only CorrectedConsumer;
the separately compiled final added module genuinely completes its
test-space transfer to full arbitrary joint PSD.

- cutoffLetter uses actual prior compactCutoff on the very same one-point
  JointTest1; label unchanged. cutoffProduct maps each letter in order and
  preserves strict positivity (topological support inclusion, no
  support on/below plane), and every letter compact. Empty list remains
  empty. cutoffProfile recurses with actual schwartzTensor and emptyTest;
  cutoffProduct_word proves equality of the actual dependent Word,
  fixed length/labels and exact new profile, no cast or reorder of field
  slots. cutoffProfile_tendsto follows recursively from prior full
  Schwartz cutoff convergence and joint tensor continuity, including
  length zero.
- productPSD_of_compact restricts the original compact tagged-product
  NNKernel to each finite approximated family at a common cutoff n.
  The same S and labels and actual reflected source Gram give entrywise
  convergence by sourceGram_tendsto. NNKernel.closed is the prior
  finite-dimensional PSD closure; no uniform bounds over all test
  degrees needed for this finite-family argument. This derives full
  product PSD, then fullPSD_of_compact_products invokes the proven
  strict-half joint density receiver with unconditional productDensity.
  Within-half contacts retained; never evaluates F's arbitrary
  noncompact bookkeeping assignment to infer source convergence.
- constructedConnectedJointPSD now transfers the constructed physical
  compact corrected product PSD result to full joint strict-half
  positivity on that very same realizedHierarchy. Still requires old
  S PSD, compact common source limits and finite D diagonal/reflection
  plus hF, hB and genuinely uniform localized hU as in compact
  construction. No independent S' exists/match/positivity hypothesis.
  This is an exact conditional full joint PSD theorem, **not** proof of
  its physical assumptions.
- hierarchyTranslation_compact improves earlier receiver's input:
  only real common displacement covariance on genuine compact product
  tagged words of same S required, not any noncompact coefficient
  covariance. The difference of actual canonical CLMs vanishes on
  ProductSet via exact product-word and translate bindings, and hence
  vanishes on all arbitrary joint tests by closed kernel/density.
  It does not prove actual physical compact-word covariance or
  combine that fact with reconstructed S' without further input.

## Final lock and independent replay evidence

All eleven modules compiled afresh with owner Lean 4.32.0, actual mathlib
81a5d257c8e410db227a6665ed08f64fea08e997 and earlier independent density
replay imports, into isolated replay-oleans, not the author .oleans.
The first ten stable source hashes matched the final lock when checked
again; separately replayed the final locked FullCorrectionReceiver.
Author's **16-entry** SHA256SUMS and dependency lock verification
matched. Exact expanded Audit.lean has **116 distinct** printed names,
each independently present once and each only depending on propext,
Classical.choice, Quot.sound; no additional axiom or sorryAx. Only
harmless linter diagnostics. Evidence: reviewed-source-sha256.txt,
dependency-verification.log, independent-replay.log, axiom-replay.log.
The final independent regression includes the extra support-only
compactified product analogues: 640 tagged-product family cases,
2560 Gram entries with eventual exact finite grid equality, rank0 fixed.
See final-regression.log. Review file SHA manifest excludes all
binary build artifacts.
