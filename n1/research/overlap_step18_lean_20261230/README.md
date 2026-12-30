# Step16 → Step18 → Step19(a): canonical joint-source reflection positivity and bounded OS reconstruction

Human operator: Renko6626. Native Dot GPT-6-Astra/xhigh and root implementation, with separately assigned AI scope/replay reviewers. Regulator: all-four-antiperiodic adjoint overlap. Research handoff for the formalization of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), within the direct overlap reconstruction target (#305; D01–D12). It is not an ownership change or a scientific score change. Previous Step16 receiver [#2060](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2060) merged with scoped acceptance, not T16 credit.

## Exact formal result

The final typed receiver is `Step18Prep.reconstructPhysicalCompact` in `PhysicalCompactReconstruction.lean`. It constructs, from the explicit physical inputs listed below, a positive kernel on the actual `Paper.Field` joint Schwartz strict-half words, the same positive-definite OS quotient and Hilbert completion, a unit vacuum fixed by translations, and a strongly continuous selfadjoint positive contraction time semigroup with commuting isometric transverse translation group. Every word keeps its complete ordered source labels and within-half contact data. No assumed positive continuum kernel or operator contraction is part of the inputs.

- `RPLimit`, `SourceComparisonTail`: arbitrary finite PSD comparison, variable-ratio scale tail and an extra fixed-observing-level vanishing remainder; cutoff at fixed observing level, then observation scale, then selected period limit. No uniform comparison multiplier or chessboard circularity. Compact finite families only need sufficiently large periods.
- `CanonicalWords`, `GradedPhases`, `SourceGram`, `CompactCore`, `CompactTensor`, `SchwartzTensor`: actual fields and full joint Schwartz tests, reversal/reflection/graded phases, support margins, compact tensor and full tensor. `actualJointTensor` is constructed with an all-order weighted Leibniz estimate.
- `CompactCutoff`, `CutoffConvergence`, `SchwartzGramContinuity`, `CompactGramLimit`: explicit smooth compact exhaustion retaining strict-half support and all within-half collisions; every Schwartz seminorm error is bounded by a constant times 1/(N+1). Joint tensor/real-antilinear reflection and actual finite source expansion are continuous, giving genuine simultaneous compact→full Gram convergence without a continuity premise.
- `TargetReflection`, `TargetReflectionInvolution`: source/Target charge convention, four actual spin matrices, internal two-spinor reversal and chirality exchange, canonical strength signs and grade/involution on all 66 labels. The matrix applies to the selected canonical physical field convention, **not** exact finite forward-plaquette covariance and not an arbitrary Z.
- `ActualCompactRPLimit`, `Step16CompactBinding`: the finite/period hierarchy is only demanded on compact tests; the carrier is definitionally the merged Step16 compact test submodule. The full source is the explicit localized-box extension of the same selected compact limit, using `Step16Joint.extendCompactLimit`. A vanishing literal degree-zero Target comparison binds normalization to the same canonical cutoff→period→volume sequence.
- `ScalarCorrection`, `ActualCompactReconstruction`: signed finite subset congruence at the actual shifted plane; if the source correction fixes the empty word, it preserves the unit. Actual compact positivity extends to all full Schwartz strict-half words.
- `HilbertCore`, `VacuumNormalization`, `CanonicalCompletion`, `CanonicalOSFlow`, `ActualWordFlow`, `CanonicalSourceFlow`: Gram radical/null cross terms, algebraic quotient, dense completion, source vacuum, bounded orbit/doubling argument, positive selfadjoint time and transverse action on the same space.
- `SchwartzTranslationContinuity`, `HierarchyTranslationLaws`, `PhysicalCompactReconstruction`: true parameterized translation continuity on full joint Schwartz tests (weighted mean value using one additional derivative), and exact relative-shift identities deriving time balance and transverse invariance from the single common source translation law (Step17). The final physical receiver uses actualJointTensor and targetLabelReflection, not independent abstract tensor or R.

The earlier `ActualRPLimit` / `ActualReconstruction` interfaces are also included as supporting conditional versions. The all-period/whole-Schwartz finite-source premise in those versions is stronger than the source actually needs. The final compact-only version is the intended receiver.

## Physical inputs still not discharged

1. Actual field-labeled compact cutoff, fixed-period and selected volume limits, genuine common physical source choice and the localized jet bound. A literal strictly-time-ordered Target comparison does not by itself supply the full contact prescription.
2. Actual finite-word reflection comparison to a PSD auxiliary at fixed observing level and sufficiently large selected period, with the compensated common signed partition, complete source read support and the canonical (not finite-forward-field) identity. The final theorem **uses** this comparison; it does not construct the auxiliary law.
3. Actual nonsingular signed lattice denominator and degree-zero Target/compact source match on that sequence. Higher-order literal Target identification, common renormalization/coupling/scale trajectory across all sources and contact agreement are not established by the zero-point normalization proof.
4. Actual finite scalar subset/source correction map, empty-word preservation, supported coefficients and exact corrected hierarchy/plane identity.
5. The common full source translation invariance law (Step17) and the diagonal correlation-orbit bound (Operators/Slab). Scalar time balance, transverse invariance and both continuity laws are now *derived*, not supplied independently.

No claim of T18/T19(a), generator spectral positivity, forward cone/Poincare, Wightman fields, SUSY or T/E/V closure. The Hilbert construction is bounded translation reconstruction only. Independent review is separately attributed native AI review; not human referee or cross-family score acceptance.

## Replay and dependencies

See PLAN.md for immutable input pins. Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0. The assembled owner project uses previously compiled exact Target blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a (latest owner's 967fa99dc901bf0d66349b641fde1156cf62364c differs only in docstring). Local dependency header narrowing is recorded in merged Step16 packet; no Target body change. The pinned donor build `lake build +YM.Hilbert.Kolmogorov:olean` completed with 2705 jobs. The full owner graph and score are not claimed checked.

First replay the published [Step16 packet](../overlap_step16_lean_20261230/replay.sh) to produce its `lib/Step16Prep/Partition.olean`; then use:

```sh
./replay.sh /path/to/assembled-owner-project /path/to/output /path/to/step16-replay/lib
```

The script builds only these own modules in an isolated namespace with own-import renaming, and checks all emitted axioms against the standard three. The combined `AuditFull.lean` deduplicates component audits. See final replay logs and hashes; source-by-source review reports remain distinct.

**Final exact replay:** 29 implementation modules plus AuditFull, EXIT 0; 276 distinct declarations audited, all using only standard Lean axioms (including 3 axiom-free declarations). Two noncritical Lean linter warnings are retained in logs. Independent compact and physical review separately replayed the exact sources; independent Gaussian-rational matrix cross-check reran successfully on all four axes and all 66 labels.
