# Independent gauge-marginal reflection counterexample review

Input 0cd2d3ce88e3c113ecedaaa5f14d15549c02434d, Wilson D06 Issue #300 / PR #303. Human Renko6626; native ChatGPT Astra fresh_scope_audit derived the leading actual connected hopping loop, independent native Astra proof_audit reviewed the measure, loop combinatorics, signs, Haar integral and normalization, parent independently replayed and supplied the conservative analytic Cauchy tail certificate. No Codex.

Disposition: PASS for actual gauge-only finite-regulator diagonal RP failure at beta=0 and sufficiently large positive m only. The reviewer independently reproduced spin traces [64,-32;-32,64], verified each marked Haar link must occur, counted 8 cyclic rootings per four orientation pairs, verified the two isolated plaquette contributions and their exact cancellation after centering, and the -1/24 connected coefficient. The actual AP/P original positive Majorana denominator remains. N even >=6 avoids the other cut. The plaquette test touches the fixed plane at a vertex but reads no shared boundary link. No result for strictly buffered physical qpoly tests, running negative mass, other axis reflection or continuum is asserted.

## Replays

`python -I -B check_gauge_diagonal_loop.py`: 160 exact Clifford, figure-eight tour, normalization and tail checks passed.

Lean 4.36.0 with Mathlib, `lake env lean -t0 -DwarningAsError=true /absolute/path/GaugeDiagonalLoopAlgebra.lean`: exit 0, six declarations; the two exact computational Clifford declarations use propext only, other rational equalities at most propext, Classical.choice and Quot.sound. No sorryAx, custom axioms, or warnings. The formal file verifies the finite Clifford and rational identities only. Haar integration, hopping expansion and uniform finite-volume error use the written proof.
f7ee7cf3e18c60954eb5b9e9ac6a159f53291f689dd0082d5c0ec1c1a66b2970  gauge_diagonal_rp_heavy.md
eeda9597c55f9323e59a6254ea940094d4c9b72f2638248a0ddd409884aba295  GaugeDiagonalLoopAlgebra.lean
8f155e7586afa31dce7ff59e4b8a54e0572a7952efe20b4bc2782da5827d8e93  check_gauge_diagonal_loop.py
