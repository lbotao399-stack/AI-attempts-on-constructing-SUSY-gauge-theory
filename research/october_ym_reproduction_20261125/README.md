# October pure Yang–Mills: reproduction and understanding first

**Current objective:** completely reproduce and understand the 28 October 2026
pure Yang–Mills construction before starting new supersymmetric extensions or
score-target work. This is Li Botao's direction of 25 November 2026.

Task: [#112, `october-pure-reproduction`][task]. Branch:
`work/october-pure-reproduction-20261125`. Project input:
`682f6360f0271a86f725d44f710d76970e974520` on `main`.
The accumulating implementation and review are in [PR #113][pr].
Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro, with separately
attributed source, mathematical-reading, replay and review roles.

## Reproduction status

**Complete independent reproduction has not yet been established.**
The official source-integrity stage has passed on a separate local copy.
The pinned Lean 4.32.0 toolchain and dependencies have been installed, the
dependency cache has completed, and the official full source build is running.
At 17:16:45 UTC on 25 November, 2,943 project modules had compiled freshly,
including 2,937 `YM` modules, without a source-build error. The log contained
60 warning lines, including the expected reference-challenge `sorry` and
original linter warnings. The exact submitted-target import closure contains
9,470 project modules, of which 9,457 are `YM`; cached external package
modules are outside that count. These are source-closure and progress counts,
not a runtime estimate or successful completion of the build. Both
supplementary audit queues were still waiting and had issued no Lean commands.
Live and final compiler evidence is retained under [replay/](replay/).
The official runner's `result.json` is authoritative for its own run;
`running`, `failed`, and interrupted runs are not successful verification.

| Acceptance gate | This run's status at the ninth mathematical checkpoint |
|---|---|
| Original submitted bytes | Passed: 9,508 files |
| Review source and OS correspondence | Passed: 43 review files; four exact correspondence declarations |
| Pinned toolchain and dependency installation | Lean 4.32.0 and nine dependency revisions checked |
| Complete original submission build | Running; not yet passed |
| Fresh 43-module review and 13 required axiom reports | Pending the original build |
| Pinned Comparator/exporter and all four controls | Pending |
| Original, combined-acceptance and OPE Comparator endpoints | Pending |
| Closing integrity check and official `all` success | Pending |

Historical source receipts and PR #53/#111's bounded checks are useful inputs.
They are not added to this run's completed-gate count. The original 17-headline
audits and seven explanatory examples also have separate status from the
current official `all` runner; see the [acceptance audit](source_identity_and_acceptance.md).

## What has been reconstructed mathematically

1. [Finite law, coupling conventions and the exact limiting statement](foundational_derivations.md):
   the compact Wilson integral and its denominator; all factors in the action;
   the actual uniform running statement; renormalized local insertions;
   full ultraviolet convergence followed by infrared subsequence extraction;
   the selected centered stress-trace coefficient.
2. [Exact blocking derivation](exact_blocking_derivation.md): all site and bond
   tag sums, Haar-noise normalization, the complete positive kernel, the
   justified interchange of integrals and preservation of the original
   vacuum denominator at every depth.
3. [Actual pure-gauge supplier chain](understanding/pure_supplier_chain.md):
   the full activity class; `Intake` and `Stamp`; actual physical `Income`
   and `Remainder`; same-history shooting; the Cauchy argument; the mixed
   hierarchy, phase construction and reconstruction. The outstanding deep
   proof-reading obligations are listed explicitly.
4. [Source identity, public meaning and acceptance gates](source_identity_and_acceptance.md):
   exact revisions, the same-witness requirements, scalar OS scope, separate
   OPE witness, all official pass conditions and historical evidence.
5. [Stationary quadratic energy](understanding/stationary_energy_derivation.md):
   the complete color-valued field, rooted correction and penalty term give
   exactly the coarse quadratic action. The linear response is identified
   by all three inner-product identities, including its norm, without
   discarding field directions.
6. [Physical coupling reset](understanding/coupling_reset_derivation.md):
   the regular and forced activities enter the same residual. The paid
   estimates give the strict lower slope, a unique interval root and its
   continuity. The output retains the same full density and recipe.
7. [Calibrated history and uniform running](understanding/history_selection_and_running.md):
   the exact lower and upper crossing margins are `-1/8` and `1/4` of the
   leading block logarithm. Nested intervals preserve all previous step
   certificates. The accumulated error divided by logarithmic scale
   vanishes uniformly in the cutoff and physical period.
8. [Connected-source propagation](understanding/connected_source_propagation_derivation.md):
   the finite nonrepeating rooted-family recursion gives `exp(γ)-1` from
   the actual weighted activity budget. The source prefactor and both
   halves of the cover-exponent reserve are retained. The repeating
   Mayer-log series is derived separately in unit 18.
9. [Full ultraviolet Cauchy argument](understanding/uv_cauchy_derivation.md):
   fix the physical data and coarse level before choosing the intermediate
   level and then the ultraviolet cutoff. The complete source tail,
   vacuum normalization, complex derivative estimates and quotient
   comparison give the Cauchy bound; extension from ancestral points is
   a subsequent step on the same full ultraviolet sequence.
10. [Scalar Osterwalder–Schrader derivation](understanding/scalar_os_derivation.md):
    the actual diagonal-flat test domain, all-arity factorial bound,
    reflection-positive finite sums, compact-cutoff estimate and
    cluster domination are derived with their complete hypotheses.
    The four-dimensional center-weight integral is exactly `16`.
11. [Complete one-loop coefficient](understanding/one_loop_coefficient_derivation.md):
    the full determinant variation, vector and ghost factors, raw second
    derivative, invariant color form, angular moments, radial measure and
    Fourier normalization give `-11*G.casimir/(24π²)` for the coefficient
    of the kinetic `log L` term. The three momentum regions retain the
    full error `A + A/(32π²) + 3D/(16π²)`.
12. [One-loop physical supplier and history passage](understanding/one_loop_supplier_provenance.md):
    the complete Ward and symmetry argument identifies the kinetic jet;
    finite-volume Hessian matching, the paid fluctuation bound and actual
    history constructors retain the same coefficient. Fixed strip and
    budget choices precede the block and later shell parameters.
13. [Uniform matrix remainder](understanding/one_loop_uniform_remainder_derivation.md):
    complete inverse derivatives, the full vector coercivity identity,
    all four bubble factors and both tadpoles give the error
    `D/flay(k)^3 + D*μ²/flay(k)^6`. The family proof supplies common
    constants before choosing `μ = 1/L.val`. Its universal metric input
    is constructed in unit 19. Physical Taylor extraction and its immediate
    analytic payments are expanded in units 27 and 34; the actual stationary
    branch is expanded in unit 38. Weighted inverse and remaining analytic
    suppliers keep their stated boundaries.
14. [Joint large-field and packet producer](understanding/large_field_packet_producer_derivation.md):
    the common energy grant, correlated Gaussian estimate with shared
    warning witnesses, chart normalization, all six inherited logarithmic
    channels, determinant chains and local factors give the complete
    fixed-sector integral bound. Every factor reads the same Haar and
    Gaussian variables; no independent-warning factorization is assumed.
15. [Ordered infrared extraction](understanding/ordered_ir_extraction_derivation.md):
    the two compactness steps, exact cell measure, distinct dominating
    functions and reflection-positive limit retain one common table.
    Full ultraviolet convergence identifies the old fixed-period limits
    on the full mesh. The outer period sequence stays selected. The
    phase-average identity is derived under its actual representation
    and homogeneity hypotheses.
16. [Compact character measure](understanding/compact_character_measure_derivation.md):
    the complete commutative operator algebra, cyclic vacuum, Gelfand
    transform and positive state produce the probability measure.
    The separating vacuum and continuous test functions establish full
    support. The whole-word phase average retains the same table and
    its separate homogeneity hypothesis.
17. [Local nonlinear defect](understanding/local_nonlinear_defect_derivation.md):
    actual chart remainders, complete weighted rows and their adjoints,
    exact exterior-derivative cancellation and simultaneous block gauges
    give the nonlinear bounds with common coefficient `6C²+C`.
    The original gauge-field arguments, whole path lengths and the
    distinct `fiery`, `largeT`, `temp` and `till` scales are retained.
    The unhit small-link gauges are constructed in unit 21; the remaining
    E01/E03/E04 direct producers are expanded in unit 33; their analytic
    Funds and nonlinear-field suppliers retain their stated scope.
18. [Repeated Mayer logarithm](understanding/repeated_mayer_log_derivation.md):
    the full repeated-label series keeps `1/(m+1)!`. Parent counting
    gives `binomial(2m,m)*m! ≤ 4^m*m!`; graph cancellation precedes
    absolute values. The finite identity follows from the exact
    differential equation, establishing positivity before taking a real
    logarithm. Two summable majorants justify the countable limit.
19. [Full metric at every period](understanding/all_period_metric_derivation.md):
    all-history noise, regular harmonic values, the reciprocal collar,
    full inverse and analytic matrix root produce one cover metric
    before choosing a torus. Exact Fourier normalization retains the
    same bounds for every positive period. All seven `Floor` fields,
    physical installation and the full top replacement are retained.
20. [Ground-algebra commutativity](understanding/ground_commutativity_derivation.md):
    four complete translated words, all six time gaps and the full
    orthogonal label action establish the middle exchange in vacuum
    matrix elements. Dense whole-word vectors and two continuity
    extensions give the commutativity of the actual closed algebra.
    The long-time whole-word limit is derived in unit 22 and the original
    slab/Steady producers in unit 26; chamber construction remains separate.

21. [Unhit small-link gauges and actual paths](understanding/unhit_gauge_stitches_derivation.md):
    exact slab counting, macro averaging, predictor branches and actual
    forest hikes construct the E08/E02 gauge used by the nonlinear step.
    One chosen gauge controls the whole required window for the fixed
    anchor. The two predictor branches, seam endpoints, integer floors
    and every power of the radius are retained.
22. [Complete long-time word limit](understanding/whole_word_train_limit_derivation.md):
    the actual heat limit gives the exact two-term norm estimate
    uniformly in arbitrary transverse displacements. Anchored recursion
    retains the whole ordered operator product, and the empty-word
    pairing gives the scalar limit used by the character construction.
23. [All-history filters and every alias](understanding/all_history_filter_alias_derivation.md):
    tracker existence and the literal block average give the principal
    coefficient and `4+8/3=20/3≤8` induction. All four alias directions
    contribute the complete bound `256`; nonzero aliases retain the
    common reciprocal collar. Feed, high-frequency, noise and drain
    costs remain on the same history with their exact scale thresholds.
24. [Signed forced-density scalar restoration](understanding/forced_scalar_restoration_derivation.md):
    the deleted-gas logarithm, signed regular subtraction, unhealthy
    scalar compensation and repeated-address exponential reconstruct
    the full forced gas. Both kinds of factorial and every original
    incidence and inventory test remain. Absolute sums justify the
    merger, and the actual Scroll/Emit scalar normalization is retained.
25. [Actual forest-averaged physical restoration](understanding/forest_averaged_restoration_derivation.md):
    a full invertible coordinate change preserves the vacuum determinant.
    The local Haar/Gaussian comparison proves dependence on the whole
    required forest window; independent parent-block choices then
    justify the product of averages. The logarithm is formed from those
    actual averaged activities. Signed repeats, full inventories, fixed
    alphabets and every scalar factor give the exact pointwise push.
26. [Original slab operators and transverse invariance](understanding/slab_steady_producer_derivation.md):
    the complete reflected Gram word contains four copies per replica.
    Uniform scale choices and every finite word sum produce the bounded
    slab operators. Exact width padding and dense readback give one
    coherent family. Full orthogonal covariance and the heat limit
    separately prove transverse invariance of the whole unselected
    heat-fixed space, before any phase-uniqueness selection.

27. [Physical Taylor extraction and paid remainders](understanding/physical_taylor_extraction_derivation.md):
    the full stationary third/fourth tensors, all three negative inverse-Hessian
    exchange terms, exact 1/6 and 1/24 normalizations, and successive whole-activity
    subtraction. The actual nonlinear/loop payments retain every rate and the
    strict exponent reserve 1/160. The immediate analytic payments are
    expanded in unit 34; deeper stationary and weighted inverse inputs remain.
28. [Common countable word horizon and heat selection](understanding/countable_phase_heat_selection_derivation.md):
    one horizon is chosen before the character tables and chambers. Full-word
    continuity and the complete second-moment identity give a common
    almost-everywhere zero vector defect, then the dense-span unique-heat
    conclusion and the original existential selection.
29. [Norm-dense whole-word algebra](understanding/norm_dense_algebra_producer_derivation.md):
    continuous complete-word families, full multilinearity, ordered finite
    products, adjoints, complex span and norm closure produce the actual
    dense sequence. Ambient operator-space separability is not assumed.
30. [Operator-norm slab derivatives](understanding/slab_norm_derivatives_derivation.md):
    exact local buffer prices and full exterior-word derivatives give a
    uniform remainder in the actual Gram norms. Dense extension, norm
    continuity and the all-label induction prove every finite order, with
    the original derivative labels retained in character chambers.
31. [Complete-word Theme producer](understanding/word_theme_producer_derivation.md):
    both dense exterior-word spans give the actual permutation, unit,
    adjoint and full multilinear identities. One locally fixed shift and
    width carry the original slab regularity to the complete word algebra.
32. [Sharp slabs in every character chamber](understanding/character_slab_transfer_derivation.md):
    complete trains have exact 2n operator and 4n Gram powers. The original
    power argument removes the fixed character/exterior constant. Dense
    equality gives one operator bounded by the original norm, including
    zero, and preserves the same all-copy constants for every character.


33. [Actual E01/E03/E04 analytic producers](understanding/gauge_analytic_producers_derivation.md):
    complete cover multiplicities, all kernel rows and columns, every natural
    path label, both cutoff branches and the global selector give the actual
    field bounds. The exact count is `25(2P.j+17)^4+P.j+15008`.
    Complete column sums retain their positive block-size power.
34. [Analytic physical Taylor payments](understanding/physical_taylor_analytic_producer_derivation.md):
    all six Lapis receipts retain the full stationary graph, Hessian,
    inverse/logdet recursion, complete atom family and every Jacobian factor.
    One simultaneous radius purchase supplies all eleven Pigment conditions
    before choosing the coupling; extensive cardinality costs stay explicit.
35. [Full character derivatives and stress laws](understanding/character_derivative_stress_transfer_derivation.md):
    one continuous character evaluator acts after complete operator identities
    have been established with both exterior words. A single placement contains
    the whole window; its shell weight excludes every collision and gives
    full operator-valued integrability. Original derivative/stress labels and
    both signed shell identities pass to every receiving table.
36. [Complete mixed-cell estimate and continuum passage](understanding/mixed_cell_continuum_derivation.md):
    the root of each entire exterior group is bounded using all fine-cell
    copies, then all groups and main fields enter one coarse expectation.
    Exact `5d−d−d=3d` margins price finitely many residue patterns.
    Fixed-period cutoff convergence, the selected period limit and full
    configuration continuity preserve the whole bound and replica exponents.

37. [Actual density covariance and certification](understanding/density_covariance_producer_derivation.md):
    the complete covariance, affine mean, Haar/Gaussian measures and all tags
    pass through the fixed-forest gauge change. Cross-forest comparison uses
    the entire required local marginal. Exact renewal marks and tail factors
    retain the threshold before all periods; Captain's finite-period analytic
    germ and its remaining derivative suppliers keep their stated scope.
38. [Actual physical stationary branch](understanding/physical_stationary_branch_derivation.md):
    the complete signed score and all-leg payments give a common positive
    Hessian on the purchased ball. A fixed inverse gives contraction `1/4`,
    center bound `R/4` and image bound `R/2`. Local analytic germs agree by
    uniqueness on the same closed zone, then the original physical graph
    transports stationarity to every actual tag and kernel choice.
39. [Complete character hierarchy](understanding/character_hierarchy_producer_derivation.md):
    every character acts on whole words. A positive full Gram element gives
    point and arbitrary joint-test reflection positivity. Original norm
    smoothness, derivative identities and uniform complete-word caps give
    every derivative order. All seven hierarchy fields are proved before
    choosing the receiving chambers and before unique-heat selection.
40. [Strict complex times and the full joint boundary](understanding/relativistic_continuation_derivation.md):
    finite-span heat contraction and positive complex-time calculus give the
    complete padded insertion train. Exact width cancellation supplies one
    multilinear strict-time function; tested Cauchy–Riemann identities and
    finite Taylor cancellation give every ordered-height boundary approach.
    Uniqueness compares continuations of the same hierarchy; later spectrum,
    locality, field domains and selected-vacuum uniqueness remain separate.

41. [Complete weighted inverse and shifted Green estimates](understanding/weighted_inverse_producer_derivation.md):
    exact shell sums and full exponential conjugation retain half the
    positive gap. The shifted Green estimate holds for every nonnegative
    shift, and the original complete tensor recurrence retains one energy
    denominator. Receipt's charge `m/2` gives weighted amplitude `4/m` and
    the distinct counting bound `4/m^2`, on the same physical graph.
42. [Ordinary reflection of complete word operators](understanding/ordinary_reflection_producer_derivation.md):
    the full finite-family square, all four signed terms and the ordered
    limits give a nonnegative vacuum square. The whole adjoint identity
    and separating vacuum then give operator equality. Generic lattice
    sampling, continuity and complete multilinearity extend it to every
    configuration and original label; the actual physical Grill supplier remains explicit.
43. [Individual rotations and the full orthogonal group](understanding/individual_rotation_producer_derivation.md):
    common-translate identities and ordinary reflection handle both
    time orientations and the zero-time case. Conjugated reflection gives
    the complete pair identity; full cyclicity gives operator equality.
    The finite hyperplane-reflection product yields every orthogonal
    transformation before choosing any character.
44. [Complete relativistic spectral support](understanding/relativistic_spectral_support_derivation.md):
    the full Fourier normalization and moving-test cancellation give
    the exact damped identity. Exponential decay and Schwartz approximation
    exclude each forbidden half-space. The actual Lorentz-transformed
    whole labels and separating boost then give zero total momentum and
    every future-directed suffix momentum of the same boundary distribution.

The source-level point recovered beyond the prior conditional-reset audit is
`VerifiedReset.Use.Machine.packet`: it supplies both `Income` and `Remainder`
from the same actual output construction. `Return.physical_shape` supplies
the full evaluator identity, and `Return.remainders` retains its recipe
witness. `Factor.worksNow`, the exact moves, and history selection then
retain these properties. This is a traced proof interface; the deep analytic
providers have separately recorded detailed readings below; the remaining
frontier and complete replay still have to be closed.

The forty source registries under [understanding/](understanding/) cover
708 distinct source files and 6,893 distinct declaration locations. They record exact
file hashes and declaration tokens, distinguish definitions from proof-body
readings, and identify imported estimates. Their checker authenticates local
file identity and token locations only. It does not prove a supplier edge,
run Lean, or certify the mathematical reading. Registries overlap and their
counts must not be added as if they were disjoint.

## Exact source pins

| Material | Revision |
|---|---|
| Review package | `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8` |
| Original October source | `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` |
| Existing broad reproduction, PR #53 | `0cc8a040cff477151e94472f83aa8835f324fcc0` |
| Existing Claude recovery, Issue #85 | `20c520299e98e1c669942e54bbc4b8cd8f663b15` |
| Existing independent inheritance audit, PR #111 | `0d6283ea26755b4393ee75194c68b03fc33a6427` |

The target is OpenAI's **28 October** submission. Craig's chiral-fermion
measure paper and the earlier Alpöge–Sussman–Claude draft are different
sources. The original source is preserved unmodified in the review package.

## How to replay the official construction

From `submissions/openai-20261028/` of the pinned committee repository:

```sh
python3 scripts/verify.py integrity
python3 scripts/verify.py all
```

Use the pinned Lean, Mathlib, Comparator and exporter versions. Do not upgrade
dependencies. The full run must pass its own build, fresh review, axiom audit,
control, endpoint and closing-integrity requirements. The source's documented
development Comparator launcher does not provide Linux/Landrun isolation.
Our replay record lists local setup, resource adjustments and actual failures.

## Completion and next work

The first prerequisite is the **complete unchanged-source replay**, including
all three substantive Comparator endpoints. In parallel, continue from the
reading frontier recorded separately in each derivation: higher stationary
derivative envelopes and native full inverse/tensor suppliers; the Funds and
nonlinear-field inputs behind E01/E03/E04; dominated derivative suppliers
behind Captain's analytic germ; the physical centered CellHyp producer and
common PointLimits existence; the actual physical Grill supplier for ordinary
reflection; and C07–C29 covariance, full-tube continuation, locality and
field-domain reconstruction with the final same-witness assembly.
Weighted inverse, ordinary reflection, individual rotation and C05–C06
spectral support now have bounded derivations with distinct reviews.
The [ninth acceptance manifest](review/checkpoint_9_manifest.json) binds
these 44 accepted units. The physical-centered-budget, relativistic-covariance
and full-tube units remain outside this checkpoint.
Each completed reading unit must give its exact
hypotheses, formula, estimate, supplier and source. The checkpoint manifest
binds the reviewed note hashes; it does not convert the remaining imported
estimates into completed derivations.

Source pointers and successful compiler checks do not by themselves constitute
an independent human-readable derivation of every analytic estimate. These
two parts of the task have separate acceptance records. Existing supersymmetric
milestones and scores are unchanged. No new mass-gap or uniqueness claim is made.

## Attribution and review

| Contribution | Author/executor | Separate internal AI review |
|---|---|---|
| Source and acceptance audit | `identify_october_source` | Root source/integration review |
| Pure supplier chain and source registry | `ym_proof_understanding` | `identify_october_source` |
| Foundational and exact-blocking derivations | Root | `identify_october_source` |
| Stationary quadratic energy | `identify_october_source` | `ym_proof_understanding` |
| Coupling reset, calibrated history and scalar OS bridge | Root | `identify_october_source` |
| Ultraviolet Cauchy and connected-source propagation | `ym_proof_understanding` | `identify_october_source` |
| Complete one-loop coefficient | Root | `ym_proof_understanding` |
| Physical one-loop supplier and uniform matrix remainder | `ym_proof_understanding` | Root |
| Joint large-field and packet producer | `identify_october_source` | `ym_proof_understanding` |
| Ordered infrared extraction | Root | `identify_october_source` |
| Compact character measure | `pure_ym_replay` | Root |
| Local nonlinear defect | Root | `identify_october_source` |
| Repeated Mayer logarithm | `identify_october_source` | Root |
| Full metric at every period | `ym_proof_understanding` | Root |
| Ground-algebra commutativity | `pure_ym_replay` | `ym_proof_understanding` |
| Unhit small-link gauges and full stitches | `identify_october_source` | Root |
| Complete long-time word limit | `pure_ym_replay` | `identify_october_source` |
| All-history filters and aliases | `ym_proof_understanding` | `pure_ym_replay` |
| Generic signed forced-density restoration | Root | `identify_october_source` |
| Actual forest-averaged physical restoration | Root | `identify_october_source` |
| Original slab operators and transverse invariance | `pure_ym_replay` | Root |
| Physical Taylor extraction and paid remainders | `ym_proof_understanding` | `identify_october_source` |
| Common countable word horizon and heat selection | `pure_ym_replay` | `ym_proof_understanding` |
| Norm-dense whole-word algebra | `pure_ym_replay` | Root |
| Operator-norm slab derivatives | Root | `pure_ym_replay` |
| Complete-word Theme producer | `pure_ym_replay` | Root |
| Sharp slabs in every character chamber | Root | `pure_ym_replay` |
| E01/E03/E04 analytic producers | `identify_october_source` | `ym_proof_understanding` |
| Analytic physical Taylor payments | `ym_proof_understanding` | `identify_october_source` |
| Full character derivatives and stress laws | `pure_ym_replay` | Root |
| Complete mixed-cell estimate and continuum passage | Root | `pure_ym_replay` |
| Density covariance, local marginal and certification producers | `identify_october_source` | `ym_proof_understanding` |
| Actual physical stationary branch | `ym_proof_understanding` | `identify_october_source` |
| Complete character hierarchy | `pure_ym_replay` | Root |
| Strict-time continuation and complete joint boundary | Root | `pure_ym_replay` |
| Complete weighted inverse and shifted Green producer | `ym_proof_understanding` | `identify_october_source` |
| Ordinary reflection of complete word operators | `pure_ym_replay` | Root |
| Individual rotation of the complete character algebra | `pure_ym_replay` | Root |
| Relativistic spectral support of the same boundary | Root | `pure_ym_replay` |
| Actual compiler replay and receipts | `pure_ym_replay` | Root receipt/source audit |
| Current priority and repository integration | Root | Separate packet review |

Review files are in [review/](review/). These are distinct internal AI reviews,
not external human refereeing. Only the specifically recorded compiler
executions are formal checks. All earlier work retains its authorship and
task ownership.
The stationary review is [stored beside its derivation](understanding/stationary_energy_source_review.md).

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/113
