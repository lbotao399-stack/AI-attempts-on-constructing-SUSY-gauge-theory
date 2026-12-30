# Step17 microscopic translation average and actual finite scalar source

Operator Renko6626; native Dot subagent implementation; local-only, no Codex,
no repository writes or score updates. This is a finite algebra and geometry
supplier for the owner #1639 Step17 transport of the canonical Step16/18 source.
No prior locked packet has been edited.

## Physical source and result

The source is `n1/research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md`,
§§1–3, especially equations (2)–(5). At each common cutoff, let a be the
microscopic spacing and M a positive integer (physically M=a0/a). The scalar
subtraction C is the even positive-degree scalar polynomial in the exponent,
and Zns is the same integrated source with these scalar placements omitted.
These coefficients must use the physical parity and source convention of the
prior exponent packet. This packet constructs the actual coefficient-wise
operator P over exactly M^4 representatives of the four-dimensional microscopic
cell, rather than taking PC as a separate abstract input.

- `ResidueAverage.lean` defines the finite group `(Fin 4 → ZMod M.val)`, its
  canonical nonnegative integer representative, and its normalized sum. Its
  representative is integer **Euclidean remainder**, including negative input
  shifts. `mesh_coarse` ties literal real displacements `a*M*q` to the same
  microscopic integer geometry used by `CanonicalTranslationLimit`.
  From C periodic under coarse shifts, `avgWith_independent` proves
  representative-system independence and `avg_invariant` proves invariance
  under all microscopic translation shifts by the actual residue permutation.
  `avg_const` proves the exact normalizer, including M=1. Finally,
  `averaged_coboundary` proves PK−K=C−PC from the exact equation
  K(T_d f)−K(f)=C(f)−C(T_d f). This last result does not assume or construct a
  logarithm; it consumes the connected difference law. A separate log module
  may supply that law using the normalized even source.
- `CoefficientTransport.lean` proves that a grade-preserving common letter map
  pulls back the literal signed positional coefficient convolution, powers and
  factorial exponent. The position masks are unchanged even for repeated
  letters, and the full Koszul sign is retained. Thus no generic algebra-map
  axiom or assumed naturality of the exponent is required.
- `ProductAverage.lean` specializes the entire result to the real canonical
  product-profile carrier `Step17Prep.Product.Letter`, with the exact physical
  `Paper.Field` label, `JointTest 1`, the `translateTest` already used in the
  Step19 actual word flows, and the same joint Schwartz tensor. The lemma
  `product_toWord_translate` proves that mapping the one-position tests is the
  same as the canonical Word translation of the actual concatenated joint test;
  `product_wordEval_translate` evaluates it in the same canonical hierarchy.
  Averaging preserves empty coefficient zero and evenness, so these properties
  of PC need not be supplied again. In `averagedFiniteSource`, P is the actual
  constructed residue operator. The named theorem
  `averagedFiniteSource_identity_and_invariant` proves the exact conjunction:

      A.oldSource = exp(-C) ⋆ Zns       (by definition)
      A.newSource = exp(-PC) ⋆ Zns      (by definition)
      A.newSource = exp(C-PC) ⋆ A.oldSource
      A.newSource(T_d f) = A.newSource(f) for all integer 4-vectors d.

  The last two are the same finite source record and use the earlier proved
  factorial exponential, rather than an assumed action on correction factors.
  `product_averaged_coboundary` gives the literal connected identity in this
  same carrier if the physical difference law is supplied.

## Boundaries and remaining physical inputs

This proves the **algebraic averaging construction** and its covariance on the
actual ordered product-profile tests. It is not a proof of all finite physical
source supplier conditions. In particular, the supplied C and Zns must be the
ones from the same physical source, with C even and zero in degree zero,
coarse-periodic C (equation (4)) and microscopically equivariant Zns
(equation (3)). The source profile action should be interpreted with its
correct physical lift/periodic reading and AP spin signs. Neither coarse
periodicity nor microscopically equivariant full centered contractions is
inferred simply from the literal bare latticeTarget no-wrap correlations, or
from a periodically unextended compact profile evaluated in a single box.
No assertion of covariance of a fixed auxiliary insertion is made. Replacing
the scalar exponent before integration is not an average of full source
polynomials or normalized expectations.

This packet binds exact canonical product tensors, **not arbitrary joint
contact tests**. It does not construct the contact hierarchy from these
product coefficients: a physical multilinear profile functional with a
uniform product-seminorm bound on the common sequence and compatibility with
the exact hierarchy remains necessary. The existing standalone Schwartz
kernel donor supplies a route for extension (see `DONOR_SCOPE.md`), but has a
different pinned Lean version and has not been replayed or ported into this
owner project here. Cutoff→fixed-period→volume order and the common
corrected distribution sequence still need the previous limit receiver and
actual analytic source suppliers. The connected difference law and its
quantitative estimates are not claimed here. No reflection positivity,
full Step17/18, or SYM closure claim is made.

## Exact pins

- Source checkpoint read: `81802336ff39a567901c59a19f42c37f84209a6f`.
  Original Step17 task base `79291abedfb9487f0611b92140a3ba7b2ec7365b`.
  Translations source unchanged, blob `5f988c639db34254db83b538ce41e709b3d2a66e`.
- Existing one-label averaging donor `n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive/Average.lean`
  blob `f937342e2f96c5ad99af2b7c42ec4fd3bdbb69b3` handles finite-average
  subtraction and pairing permutations, not the full 4D quotient geometry or
  graded positional factorial exponent on the product-profile carrier here.
- Owner chain pinned at PR #1639 head `6bd1efd2caecae8fc69281ea92b8634e07bde2ed`.
  Imported actual Target blob `3eae9ed00cd7d846fecfd394bc818743f6308a6a`;
  owner blob `967fa99dc901bf0d66349b641fde1156cf62364c` differs by a docstring.
  Source donor pin `986dd35e0c0c930b90b0cd5886fb066ff7126be0`.
- Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`; reuse the
  previously built owner assembly and exact locked Step18/subset/translation/
  no-wrap/exponent modules. No new heavyweight dependency build, no copied
  donor sources.
- Direct dependency `subset/ProductWords.lean` SHA256
  `6006a5aa2c569259c68d3d1539ded46d2cbc4246b5fa795f1b480de070732652`;
  `translation/CanonicalTranslationLimit.lean`
  `8a03900be8ef5ad858b136e7ae08e1ae6eb9a9b76ec7d4ee4a854d31dba282c7`;
  `no-wrap/IntegerMeshCovariance.lean`
  `c44e12e51d0599ae3f0d0e250cbed9fca2bd99daaa3a35cd767563631f64b4a6`.
  The six actual-exponent sources are pinned by its `SOURCE_SHA256SUMS`.
  `replay.sh` checks all these packet manifests before compiling local sources.

## Reproducible checked evidence

`./replay.sh` (from this directory) checks the manifest of each prior packet,
compiles the three new Lean modules in the pinned owner project with the existing
compiled dependency graph, and audits all 56 public named declarations. All
three compile EXIT0; 52 standard-only axiom reports and four axiom-free
reports, no `sorryAx`. The exact regression `check_average.py` works over
rational arithmetic, including all four axes, negative shifts, arbitrary
integer lifts of representatives, repeated labels, and mixed odd/even words.
It passed 384 shift/source/coboundary checks for M=1..4 and rejected mutations:
average the entire source instead of the scalar exponent (1/2 vs 1/4), omit the
fourth axis, wrong M^-3 constant normalization, discard the Koszul signs
(-1 vs +1). The checks are regressions complementary to the Lean proofs, not
physical cutoff estimates. Independent review requested on this exact lock.
