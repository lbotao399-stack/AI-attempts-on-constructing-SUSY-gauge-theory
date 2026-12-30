# Independent native Astra review — Step18 → Step19(a)

Reviewer: native Dot `step18_independent_review`, GPT-6-Astra, xhigh; under human operator Renko6626. This is an AI scope/code review, not external human refereeing or a cross-model-family scoring acceptance. No Codex, remote changes, or edits to implementation files.

## Scope and evidence

Read project AGENTS, November construction priority, coordination and contributor instructions. Inspected PLAN.md and immutable actual source blobs: Reflection `beb174559c379ad9e4ffc9b8e89671e49aeee1ba` §§1,5; Translations `5f988c639db34254db83b538ce41e709b3d2a66e` §4; Operators `5fdc4007b02847b5bae766d53876d553a19fee4e` §1. Inspected RPLimit, ScalarCorrection, CanonicalWords, GradedPhases, SourceGram, HilbertCore, VacuumNormalization, CanonicalOSFlow, ActualWordFlow. Initial hashes saved separately.

Independent replay of seven implementation modules with pinned Lean 4.32 in the existing owner project exited 0: RPLimit, ScalarCorrection, SourceGram, HilbertCore, VacuumNormalization, CanonicalOSFlow, ActualWordFlow. `review/replay.log` records results. Emitted axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`. Dedicated imported theorem audits replayed separately.

## Sound scoped portions

1. RPLimit's `eventually t, eventually N` correctly models the source's large fixed observing level followed by large cutoff. Epsilon proof fixes t before choosing N; A(t) need not be uniform. It does not derive fixed-period positivity from the later chessboard volume estimate. Hermitian PSD closure is whole finite matrices, not diagonal-only tests. Variable-ratio lower growth is sufficient for the displayed negative-power tail.
2. Scalar correction is a full finite congruence with complex conjugation on the first coefficients. It does not assume every counterterm is positive, nor prove positivity by a norm-small perturbation. Actual source identity (9) and subset/support implementation remain inputs.
3. CanonicalWords uses full joint Schwartz tests and literal Paper.Field; full reversal/reflection is inspectable. No within-half order or distinctness restriction removes contact configurations. The field reflection supplier is not silently substituted by Minkowski Target.conjugation. Graded identities correctly distinguish odd external count from internal field spinor reversal.
4. HilbertCore kills the full Gram radical and all null cross terms, identifies the algebraic quotient with the dense span, and uses the same donor completion for the actual kernel. Arbitrary repetitions, zero lists, and complex coefficients are admitted. It is not a finite-dimensional substitute.
5. VacuumNormalization requires actual signed partition nonvanishing; it does not exploit totalized division by zero. Empty lattice word equals 1 exactly, so the same source cutoff limit can normalize the vacuum.
6. OS flow gets bounded finite-word orbits from scalar diagonal source bounds. Repeated doubling yields contraction before completion; extensions respect null relations. Selfadjointness, half-time-square positivity, strong continuity and transverse inverse/norm preservation are derived, not supplied as operator conclusions. All operators live on the same chosen Gram.H. No unbounded generator, forward cone, Poincare, supercharge or complete Target theorem is proved.

## Required source-scope repair

**High-priority integration gap:** Reflection §1 is at fixed torus period d with a second plane a half-period away and strictly supported physical words in that bounded half. Current HalfWord permits arbitrary noncompact Schwartz tests in an infinite half. Therefore `hcompare : ∀ d m w` for all full HalfWords is stronger than the cited source and has no supplied actual instantiation. It is a valid conditional theorem, not a theorem directly yielding full Step18 from the written fixed-period source.

Recommended repair: first restrict to compact/local halfwords; for each finite family choose sufficiently large periods to contain the supports (eventual d, not all d); take the period limit on that family, then use the actual canonical hierarchy continuity and half-space compact truncation to extend PSD to all Schwartz halfwords. Translations §4 explicitly describes exactly this extension. The compact approximation must keep internal contacts, and no positivity is required for finite non-PSD physical cutoff matrices.

**Medium-priority explicit suppliers:** JointTensor remains an existential analytic closure interface, LabelReflection contains only grade preservation (not the actual SU(2)/spin/clover coefficients/involutivity), and actual source cutoff/volume identification, finite comparison, scalar subset identity, source translation invariance/continuities and global orbit bound remain premises. Do not hide these under a blanket Step18Complete assumption or claim full T18/T19. SourceGram names the right types but does not itself discharge the physical comparison.

## Documentation correction

CanonicalOSFlow originally says a polynomially growing profile would not suffice. That is mathematically too strong: iterated doubling can also eliminate polynomial growth, since `(C(1+2^n t)^k)^(1/2^n) → 1`. The current supremum proof specifically uses a bounded orbit, and Operators §1 supplies that bound. Say 'this bounded-orbit proof does not accept polynomial growth as input,' not that polynomial growth cannot imply contraction. Author notified; no need expand scope.

## Current disposition

PASS for the inspected conditional algebra/analysis lemmas; NOT a full physical Step18/Step19 completion. Await source-domain-aware integrated driver and exact source supplier checklist before publication claims. No score change or live ownership change recommended. Mainline user goal is proof-chain completion, so next work should eliminate the domain mismatch and concrete source supplier gaps rather than add unrelated generic lemmas.

## Follow-up: corrected local receiver and same-space integration

The root added `canonicalEventuallyVolume`, `PSD_of_word_approx`, and `actualCanonicalLocalPSD` after the domain finding. Inspected the new proof: it fixes each finite local family, intersects eventual period fitting/comparison with eventual entrywise volume convergence, invokes the fixed-period two-stage theorem at that selected period, and uses arbitrary PSD approximations to conclude the volume matrix is PSD. This is the correct quantifier order. The generic local carrier must be instantiated by the actual compact strict-half subtype; the compact truncation and its simultaneous kernel convergence remain to be implemented/supplied.

`actualCanonicalPSD_allPeriods` remains a valid stronger-assumption convenience theorem; it must not be described as the direct fixed-period source theorem for arbitrary full-Schwartz halfwords. `actualCanonicalLocalPSD` is the intended main entry. Its hcut/hvol fields quantify over every actual hierarchy joint test, stronger than the minimum profiles needed. They are logically valid full-source-convergence suppliers, but should not be inferred from the Target's original strictly time-ordered lattice comparison alone. A weaker profile-specific receiver is possible if those earlier full-source results are unavailable.

Inspected `CanonicalCompletion.lean` and `CanonicalSourceFlow.lean`: the same S/P/R/axis/plane halfGram feeds the selected completion and both translations. There is no switch to a new Hilbert space, arbitrary positive kernel, or separately normalized vacuum. The denominator-to-unit theorem is used correctly. These wrappers PASS at their explicit conditional scope.

The semigroup author corrected the polynomial-growth statement to refer only to the bounded-orbit input of this implementation, as requested. No mathematical proof change was needed.

## Final integrated receiver review

Independent replay of `words/CompactCore.lean` and `ActualReconstruction.lean` exited 0; all six reported declarations use only standard axioms. Exact reviewed bytes recorded in `review/final-reconstruction-sha256.txt`; log `review/final-reconstruction-replay.log`.

`CompactCore` proves compact strict-half tests have positive lower margin and finite families fit below a sufficiently distant second plane. The proof does not assume local coordinates are mutually distinct. Connecting the selected actual torus periods to these planes and proving the actual comparison remains part of the physical source supplier.

`RPSourceData.positive` instantiates the local comparison theorem with the exact `CompactHalfWord` subtype, then applies kernel closure to the supplied simultaneous compact-approximation convergence. This closes the earlier quantifier mismatch in the receiver. It does not ask for a positive limit kernel as an input. Compact approximants themselves and their convergence are a remaining input rather than hidden in the theorem.

`reconstructOfSourceData` uses the actual normal translation of canonical words, the scalar-correction equality with adjoint conjugation, and the derived PSD of the uncorrected halfGram to obtain the corrected halfGram. It passes the exact S' hierarchy and derived positivity witness to `Canonical.completion` and the flow. The vacuum has norm 1 by an actual nonzero-denominator Target k=0 identity, and is fixed under both translation actions. These are one space and source, not separately constructed models. Flow existence is conditional on the five named scalar translation premises and is not an unbounded Hamiltonian construction.

**Residual source-binding caveat:** RPSourceData.cutoff/period have RawHierarchy types but are not mechanically constrained to the actual targetProfile or the author's schedule. The normalization trajectory (N,a,beta,c,Z,hden,hlim) is provided independently of RPSourceData. Its scalar limit indeed implies S' unit, so no logical error follows; nevertheless the theorem does not establish the one common physical trajectory or its relation to the author's Target lattice-to-contact-completed-source identification. A downstream theorem must supply that binding and cannot treat the current receiver as having discharged it. The scalar correction map A and exact equality hid are also supplied, not calculated from source coefficients. The physical R label reflection and product test P are explicit inputs (their concrete existence/adequacy not proved by this file). All-source cutoff and volume convergence remain stronger than the strictly time-ordered Target comparison.

**Final verdict:** PASS at the integrated conditional receiver boundary. The earlier domain issue is repaired. No new axiom or circular positivity is introduced. Do not mark T18/T19(a) fully closed or change project score: actual source instantiation, compact truncation, tensor/reflection suppliers, physical comparison, correction, source regularity, and subsequent generator/spectral work remain. This is a native same-model-family AI scope review, not cross-family score approval or human expert refereeing.
