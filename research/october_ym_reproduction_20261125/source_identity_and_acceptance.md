# October Yang–Mills: source identity and acceptance audit

Author: GPT-6 Astra Pro, acting for Li Botao, 25 November 2026.

Status: source-level audit of the published pure-gauge construction and its
verification runner. This file does not certify a new complete Lean replay or
independent reconstruction of every analytic proof. The current run's receipts
belong in this packet's `replay/` directory. No supersymmetric extension or
milestone score is asserted here.

## 1. Fix the source before interpreting its claims

The target is **OpenAI — 28 October 2026**, titled *Wilson Yang–Mills
construction*. It is the target identified in the repository's
`AGENT_BRIEFING.md` and prior October-reproduction work. It is distinct from
Alpöge–Sussman's 6 October Claude/Bałaban draft and from Craig's
`arXiv:2610.09093`, which constructs a lattice chiral-fermion measure.

| Object | Immutable identifier |
|---|---|
| Original public repository | [`yang-mills-group/OpenAI-YM-20261028`](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464), commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` |
| Committee package | [`yang-mills-group/YM`](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8), commit `b379615f559643d30b49fb2e05e1efb83d755fc8` |
| Package directory | `submissions/openai-20261028/` |
| Original distribution archive SHA-256 | `976506d8db8c962f784ef772bc0ed56fdeac555048db69e0a9f1a257ee99fa05` |
| Imported distribution | 9,508 files; 9,507 entries in its own manifest, plus that manifest |
| Imported acceptance review revision | `1dec9fa5d3ab19794d082573bc885709ec68aa3a` |
| Imported OPE review revision | `baa97b7d5ea7e8f830c667f3494a510e09f72001` |
| Submission/review Lean | `leanprover/lean4:v4.32.0` |
| Mathlib | `81a5d257c8e410db227a6665ed08f64fea08e997` |
| Comparator | `d03acab154d269c06e60e4de7e4cc85deebff94b`, Lean `v4.34.0` |
| `lean4export` | `4e7915201d3f9f04470d9eae002fa695f7cdc589`, Lean `v4.32.0` |

The package's `submission/` preserves the original distribution. `checks/`,
`verification/`, and the new runner are committee additions. The provenance
file records a local archive date of 28 October; its `openai_delivery_date` is
`null`. The date of receipt must not be strengthened into a verified sending
date. Historical repository commits in receipts need not equal either public
repository's current pinned head.

Primary provenance: `provenance/october-import.json`,
`provenance/review-imports.json`, `verification/tool-pins.json`,
`submission/lake-manifest.json`. The committee's dated assessment is
[`docs/assessment-1.pdf`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/docs/assessment-1.pdf).
Its 10 November assessment states the group's opinion that the construction
establishes a Wightman theory from Wilson scaling limits; infinite-volume
uniqueness and a mass gap are excluded. This external assessment and a local
reproduction receipt are different evidence.

## 2. What the public theorem actually quantifies over

All names below are source names. `GaugeGroup` is a closed subgroup of a finite
unitary matrix group, with a real Lie algebra identified by its one-parameter
subgroups. `GaugeGroup.IsSimple` explicitly requires nonabelianity and excludes
nontrivial proper Lie ideals. The public theorem chooses a `WilsonFamily`
**before** the requested strictly increasing volume sequence; it then chooses
a subsequence and one `Hierarchy` satisfying all its conclusions.

The definitions are in `submission/PublicTheory.lean`,
`submission/PublicWilson.lean`, and `submission/ChallengeSpec.lean`.
`submission/Solution.lean` proves `YangMills.jointExistence`; its reference is
`submission/Challenge.lean`.

| Public clause | Mathematical content that must be retained |
|---|---|
| `wilsonLaw`, `finiteMoment` | Product normalized Haar law weighted by the exponential of the actual Wilson plaquette energy; moments integrate products of the actual finite-lattice insertions. |
| `WilsonRegularity.running` | The bare action coefficient divided by the logarithm of inverse mesh converges to one positive slope, uniformly over volume. This public clause specifies positivity, not the numerical Yang–Mills coefficient. |
| `WilsonRegularity.localSupport` | Each insertion has one finite stencil in lattice units working at every cutoff and volume; gauge invariance and continuity are separate clauses. |
| `WilsonFamily.Converges` | For every separated compact smooth test: a full mesh limit at every suitable fixed volume, then the specified volume-subsequence limit. It is not an exchange of limits or a collision-diagonal limit. |
| `Hierarchy.Reconstructed` | Common-domain Wightman theory, faithful fields, full-support phase probability measure and phase-average relation, analytic continuation, and the selected theory's distributional boundary values. |
| `Hierarchy.OperatorProductExpansion` | One coefficient family in the hierarchy, finite-degree remainder estimates, a sufficiently small radius uniform in all phases and all allowed cluster/spectator positions. It does not assert convergence of the infinite expansion at a fixed radius. |
| `Hierarchy.TraceTest` | Selected centered grade-four trace field, fixed positive leading coefficient, and exclusion of the stated finite mass-shell Wick profiles. It does not exclude every possible generalized free field. |

`WightmanTheory.Axioms` contains the full named fields W0–W3. They include a
normalized cyclic vacuum, dense invariant field domain, operator-valued
temperedness, the adjoint identity, energy-momentum spectral support in the
forward cone, Poincaré covariance, and spacelike commutativity. In W0,
`uniqueVacuum` concerns translation-invariant vectors **inside the selected
theory**. It is not uniqueness of the thermodynamic limit or of all phases.

## 3. The combined committee target and its remaining semantic boundaries

`checks/AcceptanceSpec.lean` defines `CombinedAcceptance`; the proof in
`checks/CombinedAcceptance.lean` obtains the construction once from
`YangMills.constructed`. A positive blocking penalty is fixed. One family
precedes the requested extraction order; one refinement, table, and
`Spec.Final` serve every `Accepted` clause. Intermediate lemmas taking a
`Spec.Final` are conditional implications. At the final theorem that datum
is supplied by the source construction; it is not an extra assumed existence
axiom.

| `Accepted` field | Additional interpretation/check |
|---|---|
| `lattice` | Independent finite-law dictionary, including the exact coupling conversion `beta_lgt = beta_submission / representation dimension`; common calibration and full fixed-volume ultraviolet limit. |
| `phase_os` | Independent scalar Osterwalder–Schrader E0–E4 and arity-linear E0′ growth, actual integrability, and the mixed-table phase-average identity. |
| `translation` | Fixed sign and coefficient of the translation Ward identity, every central field and phase, explicit shell integrability, and cutoff-window independence. |
| `operators` | Exhaustion of registered invariant polynomial labels; the stated field-space comparison, no additional null fields, density of field words, and faithfulness. No independent canonical-Hilbert-space identification is asserted. |
| `trace_uv` | The fixed leading trace two-point law on this same selected field and phase. It is not all-orders perturbative matching. |
| `positive_lattice_probe` | A positive correlation-derived probe with the ordered lattice limits. Its normalization can depend on the selected construction and smearing; it is not an intrinsic mass or a mass gap. |
| `source` | Source reconstruction, OPE, contacts, and leading comparison conclusions are retained on the same witness. Merely bundling a source claim is not an independent semantic audit of its definition. |

### Scalar observable and its lattice origin

The exact observable is identified by
`submission/YM/Trace/Fields.lean`, `submission/YM/Trace/Center.lean`, and
`checks/SourceScalar.lean`:

```lean
Trace.state F = F.α.ensemble F.α.atPoint
Trace.traceField F = Trace.theta F 0 -
  (Trace.meanExact F : ℂ) • S.unit 4
YMOSBridge.scalarKernel F n x =
  S.useAt (Trace.state F) x (fun _ => ⟨4, Trace.traceField F⟩)
```

`Trace.theta F 0` is the trace of `F.sector.energy`.
`Trace.meanExact F` is its actual one-point expectation in the selected
phase, and `Trace.centered_zero` proves that the centered one-point function
vanishes. `YMAFBridge.same_center` identifies this field with the one used in
the source short-distance proof.

At finite cutoff, `C.O` is obtained from local sections by the engineering
factor and an invertible cutoff-dependent coefficient map. The exact formula
is `YMReview.Chain.actual_insertion_formula` in
`docs/examples/OctoberChain.lean`. This map combines inverse terminal
renormalization and inverse threshold scaling. Its finite-cutoff
invertibility does not supply uniform bounds on its inverse.

The representative of the centered trace therefore has a **renormalized
local-insertion** origin. No equality here identifies it with one unrenormalized
plaquette. `centered_trace_has_mixed_lattice_origin` in
`docs/examples/LeadingTrace-20261028.lean` yields the mixed-table correlation,
whereas the leading trace law concerns the selected phase. The phase-average
and ground-state-algebra certificates relate them; the two states are not
identified. The cited example expressly does not claim that every phase is
itself a subsequential limit of the original periodic-volume states.

### Independent scalar OS comparison

`OsterwalderSchraderAxioms 3` uses three spatial and one time coordinate. Its
tested hierarchy consists of repeated insertions of the one selected centered
trace scalar. `ZeroDiagonalSchwartz` tests are flat to **every order** on
coincidence diagonals. Integrability is proved before interpreting the
totalized Lean integral; fixed-arity regularity is supplemented by the
separate uniform-in-arity E0′ bound. Reflection positivity includes the full
specified Borchers-sequence form. Clustering concerns the selected phase and
does not give an exponential rate.

This does not independently recheck an all-field OS interface, unrestricted
contact-extension positivity, or uniqueness of contact terms. Source
Wightman reconstruction is a separate retained theorem. The four-declaration
normalized-text correspondence audit does not compile the entire upstream
OSreconstruction project. Sources: `checks/CompleteOS.lean`,
`checks/ArityGrowth.lean`, and `docs/examples/OSAxioms-20261028.lean`.

### Separate OPE endpoint

`checks/OPESpec.lean` chooses the remainder radius before both the phase and
all admissible positions. `checks/OPECheck.lean#from_source` translates the
source's eventual small-radius assertion into this explicit-radius form.
Its `constructed` theorem retains `Properties` and `CommonOPE` on the same
hierarchy, but the standalone existential endpoint does not identify that
witness with the one independently selected by `combined_acceptance`.
Applying `from_source` to the latter's already retained OPE is the available
witness-preserving implication. Neither check determines all perturbative
coefficients, uniqueness across infrared extractions, or convergence of the
infinite OPE at fixed separation.

## 4. Complete official runner gates

Run from the pinned package root, preserving original inputs:

```sh
python3 scripts/verify.py integrity
python3 scripts/verify.py all
```

The following are read from the actual `scripts/verify.py`, not inferred from
stage names. A successful individual stage certifies only its own stage.

| Gate | Exact pass criterion and record |
|---|---|
| Input integrity, before | Every imported submission file matches `october-import.json`; all imported review modules match `review-imports.json`; every packaged input in `package-files.json` matches its SHA-256. The checker does not reject every possible extra unlisted file. |
| Independent OS definition correspondence | Entire declarations `OSInnerProduct`, `OsterwalderSchraderAxioms`, `OSArityLinearGrowthCondition`, and `BorchersSequence` exist and match the bundled upstream snapshots after the documented normalization. |
| Dependency cache | `lake exe cache get` exits 0. Its success is not a source build. |
| Dependency provenance | Every dependency repository's HEAD equals its Lake-manifest pin and has no tracked changes; `lake env lean --version` contains `version 4.32.0,`. |
| Original source build | `lake build WilsonReference WilsonConstruction` exits 0. The runner records source warnings; it does not require zero source warnings. It records whether `.lake/build` existed at the start; it does not itself force a clean rebuild. |
| Fresh committee modules | Starting from `AxiomAudit` and `OPECheck`, the topological traversal reaches every local review module, has no cycle, and freshly compiles each to this run's `review-objects/`. At this pin there are 43 modules. Every compilation exits 0. |
| Committee diagnostic/axiom audit | No review log matches `error:` or `warning:`. Each of the 13 specified endpoints appears exactly once in the aggregated axiom reports. Every reported declaration, including reports beyond those 13, uses only `propext`, `Classical.choice`, and `Quot.sound`. The historical count of 96 total reports is evidence, not an additional hard-coded target. |
| Tool construction and provenance | Both tools are at their pinned commits, have no tracked changes, and their `lake build` commands exit 0. Before Comparator use, required binaries must exist; binary hashes and launcher hash are recorded. |
| Positive Comparator control | `accept` exits 0 and prints `Your solution is okay!`. |
| Negative statement control | `statement_mismatch` exits nonzero and prints `Challenge and solution theorem statement do not match: 'comparatorSmoke'`. |
| Negative axiom control | `forbidden_axiom` exits nonzero and prints `Illegal axiom detected: 'unapproved'`. |
| Negative definition control | `definition_mismatch` exits nonzero and prints `Const does not match between challenge and target 'reference'`. |
| Three substantive Comparators | Each of `submission`, `acceptance`, and `ope` exits 0 and prints both `Your solution is okay!` and `Lean default kernel accepts the solution`. Targets and permitted axioms come from the three immutable JSON configurations. |
| Input integrity, after | The three input-manifest files retain their starting hashes and every submitted/review/packaged input passes the integrity function again. |
| Complete official replay | This run has `stage: "all"`, default/all target coverage, all preceding gates, and final `status: "passed"` in `result.json`. A stopped, failed, selected-target, or individually passed integrity/control run is not this result. |

The 13 endpoint reports are the eight `YMReview.Acceptance` declarations
`finite_law_on_family`, `lattice_and_scale`, `phase_and_os`,
`translation_ward`, `operator_content`, `leading_trace`,
`accepted_of_source`, and `combined_acceptance`; and the five `YMReview.OPE`
declarations `from_source`, `phase_difference`, `constructed`,
`channel_assembly`, and `single_field`.

Comparator configurations separately check
`YangMills.jointExistence`, `YMReview.Acceptance.combined_acceptance`, and
`YMReview.OPE.constructed`. Their reference modules intentionally contain
`sorry`; a solution dependency on `sorryAx` is forbidden. A textual search
for `sorry` across both reference and solution would conflate these roles.
The runner uses `fake-landrun.sh` in upstream development mode. Linux host
execution alone would not turn this into Landrun isolation or an external
kernel audit.

## 5. Original 17-headline audit versus committee replay

The original `submission/verification/joint-headlines.txt` lists:

```text
YangMills.jointExistence
YangMills.constructed
YangMills.su2Simple
YangMills.su2Theory
YM.Nonperturbative.existence
YM.Nonperturbative.continuum
YM.Nonperturbative.continuum_with_position_tests
YM.Contacts.Solstice.celestial
YM.Pert.Position.finite_leading
YM.Pert.Position.normalized_four
YM.Pert.Parity.parityEndpoint
YM.Pert.Parity.low_read
YM.Pert.Asymptotics.comparison
YM.SharpGram.habitat
YM.SharpGram.inletFirst
YM.SharpGram.outletFirst
YM.Independent.Core.point
```

The original README records a kernel replay of 100,168 reached project
declarations out of 250,319 imported declarations for these roots; the unused
150,151 are flagged in its coverage tables. These are historical source
receipts, not counts recomputed by this file. The original commands include
`VerifyJoint.lean`, `verification/Usage.lean`, and
`verification/CompactCheck.lean`. They are supplementary original-distribution
audits; the current committee runner's `all` stage does not explicitly invoke
those three commands. The original README's statement that standalone
Comparator was not run describes its own earlier verification, not the
committee's later records.

| Historical receipt | What it establishes on its recorded machine |
|---|---|
| 29 October original-source build | Initially absent project build directory, pinned dependency cache, source build success; 2,453 recorded source warnings. |
| 30 October submission Comparator | `YangMills.jointExistence` endpoint accepted. |
| 3 November combined build | 41-module imported review bundle; `validation.json` explicitly records only three modules compiled in that invocation and `fresh_review_replay: false`. Do not call that invocation a fresh build of all 41 modules. |
| 3 November combined Comparator | Combined target accepted with four controls; source-build cache reused. |
| 3 November OPE build | Two OPE modules, five axiom reports, zero warnings; no OPE Comparator yet in this receipt. |
| 5 November packaged replay | Incremental original build using the verified cache; 43 fresh review modules, 13 required endpoints, 96 total axiom reports, four OS declarations, four controls; a new OPE Comparator pass. Submission and combined Comparator entries in the summary refer to the earlier passes. |
| 10 November worked examples | Ordinary compilations of the seven explanations/consequences using existing builds; not new acceptance targets or a fresh complete source rebuild. |

Sources: `evidence/historical/build/audit-validation.json`,
`evidence/historical/acceptance-build/validation.json`,
`evidence/historical/ope-build/validation.json`,
`evidence/release-2026-11-05/summary.json`, and `evidence/examples-2026-11-10/`.
The historical 5 November `final_human_assessment: "pending"` was subsequently
followed by the 10 November assessment. Preserve both dates and scopes.

## 6. Acceptance for this reproduction project

A complete local reproduction needs a new complete official replay receipt,
with all three endpoints, and an explicit statement of source-build reuse or
clean-build status. Understanding additionally needs source-level derivations
of the substantive analytic inputs: how the actual Wilson integrals generate
the bounds, how these remain uniform through the ultraviolet iteration, how
renormalized insertions and phase selection are connected, and how the
reconstruction hypotheses are supplied. Endpoint compilation, assumption
audits, source identity, and these derivations answer different questions.

This file checks the identity and acceptance definitions. It does not replace
the packet's ultraviolet supplier analysis, current replay receipts, or a
distinct review of the completed packet.
