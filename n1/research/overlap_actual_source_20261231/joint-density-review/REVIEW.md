# Independent native-Dot review: joint-density packet

Operator Renko6626. Reviewer: a separately assigned native Dot agent of the
same model family (not cross-family acceptance or human refereeing). Owner
PR #1639 Step17→18; independent formalization support to Issue #1655. Local
read/replay only; no Codex, GitHub write, original source modification, or
scientific score/route change.

## Verdict: PASS, scoped conditional receivers and finite algebra

The six source files and author's final 12-file lock were checked **exactly**,
not an earlier version. Isolated replay of all six into
`joint-density-review/replay-oleans` using Lean 4.32.0 / actual cached owner
project and mathlib 81a5d257c8e410db227a6665ed08f64fea08e997 succeeded. The
expanded Audit.lean named precisely 53 distinct public declarations;
independent replay yielded those same 53 and each depended only on
propext, Classical.choice, Quot.sound. No sorryAx, user axiom, or missing
audit. Harmless linter warnings in HalfDensity/CoeffBounds only.
`reviewed-source-sha256.txt`, `dependency-verification.log`,
`independent-replay.log`, and `axiom-replay.log` record the evidence.
The final source SHA manifest and upstream packet manifests
translation, no-wrap, subset, actual-exponent and translation-average
all matched. Owner Paper.Target imported blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a;
latest 967fa99dc901bf0d66349b641fde1156cf62364c only docstring change
(as verified in the earlier pinned review). Source Translations
5f988c639db34254db83b538ce41e709b3d2a66e §§1–4, Reflection
beb174559c379ad9e4ffc9b8e89671e49aeee1ba.

### 1. Strict-half product density (conditional on donor density)

- Donor `SchwartzKernel.products_dense` in main checkpoint
  81802336ff39a567901c59a19f42c37f84209a6f, exact Kernel.lean blob
  4bf1fd7f29a63c3d7ef93a761f1b1df3170438ab, is a theorem for
  unrestricted Schwartz spaces of finite products of a real Euclidean
  E. Comparing its proposition to ProductDensity with E=Paper.Space
  gives *exactly* the supplied unrestricted density hypothesis, not
  half-density, positivity, or an assumption of the sought result.
  Its Lean4.19 proof is **not** imported into this 4.32 proof graph. The
  author documented a real cross-version API probe failure; we make no
  claim of a current-version donor replay or completed port.
- `exists_half_cutoff` first shrinks the bounded **open** halfspace
  neighborhood of compact K so closure V is compact and strictly
  inside it. Mathlib smooth cutoff exists equal to one on K and zero
  outside closure V; Complex.ofReal preserves smoothness and support
  containment. The theorem uses topological support, not merely
  pointwise nonzero sets. K empty is allowed.
- For each coordinate j take its own compact projected `tsupport f`.
  Every point of a projection satisfies u<x(axis). Thus all cutoffs c_j
  equal 1 on the entire joint support, including coincident arguments.
  The product multiplier has temperate growth, so its CLM acts on the
  full Schwartz topology; multiplication fixes f both on its support
  and where f=0. Cropping each compact one-point factor has topological
  support within its corresponding c_j support and remains compact.
  Closed preimage of the closed span gives the asserted closure
  inclusion from unrestricted density. This does not require
  independence or separation between arguments within the half.
- Noncompact strict-positive f is handled by the prior verified
  `compactCutoff_tendsto` with support inclusion, so no assumed global
  positive distance from the plane. Each compact truncated support
  can use its own margin and cutoffs. The closed-span limit is the
  Schwartz-topology limit, not pointwise convergence.

### 2. Product identification, covariance, and joint Gram

- `oneCLE` is actual Fin 1 function-space equivalence; liftOne is a
  Schwartz CLM and evaluation at x0. Topological support under projection
  is controlled explicitly. `productList_word` uses dependent Fin casts
  and exact ordered label sequence and tensor evaluation, not a set of
  labels. Repeated labels/arguments retained. Rank k=0 is coherent:
  the product generator is constant 1, its span contains all constants
  on Configuration 0, the empty product list is the canonical unit.
- `hierarchyTranslation_of_product` defines the difference of two
  continuous linear maps on the *same* S(k,a), compares its action on
  compact products through exact productWordEval translation, and
  extends the closed kernel equality. Premise hP is **all real common
  displacements on actual tagged product words**, not just finite mesh
  periodicity. No full-joint covariance premise or unrelated S' enters.
- `gramLeft` is genuinely semilinear over star on complex scalars;
  `gramRight` linear. Compare exact earlier sourceGram: finite
  sum of physical label-reflection monomials on reversed, coordinate-
  reflected, complex-conjugated left profile tensored with right. No
  extra Koszul scalar is lost: the same targetLabelReflection and
  canonical source convention are inherited, not a newly defined kernel.
  Variation in profiles at fixed labels leaves reflection coefficients
  unchanged. Lean proof uses actual reflectedTest, tensor add/scalar
  laws, S continuous linear map.
- `vectorSum_measure` uses Finsupp with complex coefficients (including
  repetitions/cancellations) over actual product-test subtype, chooses
  witnesses using the proved exact product binding, and forms linear
  combinations in the Hilbert host of the original product kernel.
  The left factors receive conjugates and right factors do not. Matrix
  PSD applies to any finite family, with independently varying arity
  and label lists across members. The host needs only the product PSD
  supplied to the intermediate theorem, not arbitrary-joint PSD.
  Each joint halfword has a sequence from the span with its **same**
  test space, arity, labels via first countable Schwartz topology.
  Entrywise Gram convergence uses the existing joint tensor/Gram
  continuity and actual finite PSD limit. Hence positivity is
  transferred, not asserted.
- `jointPSD_from_finite_laws` calls the earlier proved product PSD
  receiver from actual finite record, common two-stage limits
  `s : TwoStageScalarLimits grade D (wordEval S) (wordEval S')`,
  old full PSD, diagonal and reflection laws of finite D. The record
  internally has C,PC,Zns with old=exp(-C)⋆Zns and new=exp(-PC)⋆Zns;
  no second Zns, no independent E, and no fresh product PSD premise in
  the final theorem. It does require S and S' already to be
  `Hierarchy` families of actual continuous linear joint distributions;
  it proves neither their existence nor physical interpretation from
  product data alone.

### 3. Profile linearity and finite-rank bounds

- The actual grade is determined by Paper.Field only (bilinear even,
  strength odd), consistent with pinned target. `ProfileLinear`
  varies each position with fixed label and list length. Head/twist
  recurrence for convolution correctly preserves separate addition
  and complex scalar action; twist cannot depend on the test being
  varied. Repeated labels are positional rather than deduplicated.
  Finite power and factorial exponential preserve multilinearity
  since rank-based truncation does not change under test variation.
- `split_weight`, `split_norm_sign`, `splits_card`: exact ordered
  binary partitions, product of all weights = weight(w), each sign
  unit norm, precisely 2^len masks even if two positional masks yield
  equal lists. Taking triangle inequality yields the coarse constant
  2^N A B for convolution of ranks ≤N. Power iteration yields
  ((2^N)A)^n; exponential can pad to common N because D([])=0; all
  1/n! are ≤1. Consequently corrected bound is
  2^N B sum_{n=0}^N (2^N A)^n * weight(w). This is the stated
  finite-rank estimate including N=0, zero weights and A=0.
- No bound on raw uncancelled C. D=C-PC and old Z are input genuinely
  multilinear and bounded; profileSeminorm is literal sup of Schwartz
  seminorms up to (m,m) on JointTest1, matching donor sn shape under
  corresponding one-point space choice. The result does not supply
  physical uniform constants, period-support extension, conversion
  from compact C^m estimates, or the actual donor kernel theorem.
  Empty correction exponent is 1; corrected vacuum equals Z([]).
  Normalization requires old Z([])=1 separately; no claim inferred
  from PSD or from the algebra's unit.

### Remaining obligations and source boundary

The source text Translations (2)–(6) requires actual normalized physical
C/Zns, microscopic covariance of lifted stencils and contact terms,
coarse-periodicity, same scalar replacement and common continuum
selection; donor density and kernel theorem and genuine physical
multilinearity/product-seminorm control are still suppliers. Literal
no-wrap/AP seam geometry does not replace the complete marked/contact
invariance. Step17 physical scalar D reflection and full diagonal
locality, old Step18 PSD of the same hierarchy, and cutoff-then-volume
common limits remain explicit. The fact the existing abstract
Hierarchy carrier takes all joint distributions is not a proof such
physical S/S' exists. Thus these exact conditional receivers close
real formal gaps in the transfer logic, but do not finish Step17/18
or the final SYM theorem, increase an owner formal score, or establish
scientific acceptance. The previous native family review requirement
cannot substitute for independent cross-family review under AGENTS.md.

### Independent finite symbolic adversarial tests

`check_joint_density.py` uses exact Gaussian rational pairs, independent
positional masks and ordered surjective colorings for the exponential,
with mixed even/odd labels, distinct and equal positions, zero tests and
rank 0. Separate tests on finite-coordinate arrays simulate the cutoff
product and Gram finite linear combinations; these are finite algebra
regressions, expressly not proofs of density, Schwartz topology, or
physical covariance. See final regression log for counts and mutation
discriminators.

Final run (`final-regression.log`): 1,512 exact split weights/signs,
48 independent ordered-partition exponent/correction comparisons,
288 finite-rank bound checks, 2,160 separate profile-linearity identities,
5,180 finite crop cells, 80 joint product-span bindings and 80 Gram
coefficient identities. Ten explicit mutations discriminate unsigned
Koszul, deduplication, factorial deletion, lost exponent unit, unjustified
vacuum normalization, wrong left complex linearity, label-order corruption,
nonstrict crop, shared first-coordinate cutoff, and profile-dependent grade.
Early v2 mutation fixture failed to discriminate grade variation because
the chosen coefficients canceled; the final test uses rank-one linear
coefficients with a fixed odd label and exact scaling, and kills it.
This was a test-fixture correction, not a candidate theorem change.
