# Candidate independent Lean package: Step 16 regularity and coincident-point extension

Status: local preparatory research, not claimed on GitHub, not an editor of the owner's branch, not a completed Paper step. Human operator Renko6626; OpenAI Dot; actual independent review and compiler receipt to be recorded when done. This package deliberately avoids the overlapping TargetBridge work.

## Immutable inputs
- Current main: 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d; owner #1639 bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c.
- `formal/overlay/Paper/Target.lean` blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a, actual `Paper.latticeCorrelation`, `Paper.Space`, `Paper.TimeOrdered`, `Paper.QuantumTheory.schwinger`.
- Existing written `n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md` blob 6cb1cb6755310124994ad9b99596bf95b2c66336, §§4–5. Equations (8), (9), (11): product profiles, joint Fourier extension including contacts and spatially uniform translates.
- `overlap_schedule_products_dec26.md` blob 6e9b4c707fe61b3e652d119cd70eb058fc749b41 §§2–5: original renormalized scalar subtractions across marked coincident products. No arbitrary extension of separated tests.
- `overlap_diagonal_density_tempered_dec26.md` blob d86d12b4a6a882aa7330ddf524ee465583071b7c §§1–2: sectorwise slab bound and joint Schwartz bound. This later result also supports D08/D09; only its analytic premises needed by Step16 are reused.
- November donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0 `YM/Distribution/Tests.lean` b5f73fded5a3039d5f74a84c2110e0d7913e5d7d (Probe/Distn); `YM/Distribution/Product.lean` 7a138a791a8ab184c6a4ae49be41c7c6a3d6575e (joint test products, seminorm estimates). Read manuscript Prop118.6 / Lemma118.7; donor (126.22) only separated sites. Do not copy unlicensed upstream text.
- Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.

## Exact scope and first missing supplier
Current claims Step16 D03.1/D03.2.1/D03.2.2. Step14 gives selected limits, Step15 gives infinite-volume limit; Step16 wants full all-joint-test tempered distributions and the local coincident prescription. Owner's #1639 at this pin has no Step16 module; #2018/#2040 cover finite bridge, Step05, Step07–14, T11/RG and T22, not this particular joint-test extension based on earlier written notes. Search is evidence of no obvious overlapping claim, not ownership; no external posting pending.

1. Prove exact finite actual lattice sum as complex continuous linear functional on SchwartzMap (Fin k → Paper.Space) ℂ, using unchanged evaluation coordinates, renormalization matrix, ordered field products, all signs, actual expectation and cutoff. The starter `TemperedLimit.lean` has finiteEvaluation and pointwise-limit-to-CLM; it currently does **not** import Target. It is a helper only; instantiate by actual formula rather than claim Step16.
2. Formalize the quantitative analysis in Limits §§4–5: finite product cutoff Fourier lift to arbitrary joint compact tests, polynomial decay / summable lattice frequencies, then integer translates with a smooth locally finite partition and weight (1+‖y‖)^(4k+2). Prove evaluation and sum exchange for the actual finite sum. Carry fixed-list constants and selected cutoff/period order; do not assert uniformity in k.
3. Formalize prescribed contact/Taylor replacement of Products §§2–5 from actual source functionals, keeping the finite local scalar subtractions and their consistency on separated supports. Extension is unique only after the contact prescription; tests supported away from diagonals do not distinguish delta contacts. Provide adversarial negative test. No physical estimates inferred from a general distribution extension theorem.
4. Under the *named upstream* quantitative premises, obtain exact joint distribution as Schwartz continuous linear map and agreement with same selected finite functions. Record what preceding steps really prove and what remains missing; no fictitious Step16 claim, no extra axioms or score changes. Full owner target assembly and native formal integration separately verified.

## Build
Working directory step16-prep; existing flat-assembled donor project, compile Mathlib.Analysis.Distribution.SchwartzSpace.Basic only first. No copies of upstream files to public repository. Current free disk ~1.4GiB. Keep bounded artifacts. Actual target imports may require a new isolated assembly with shared pinned dependencies; protect prior archive and worktree. 
