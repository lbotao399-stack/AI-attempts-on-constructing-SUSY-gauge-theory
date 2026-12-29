<!-- AI review of the Lean 4.32 text (sha256 of Defs.lean 7fddcc5f2f09f59c6fbff518cf2bc52ca0384217839f14fd12f51d519fb767a4). Same model family as the author; not human refereeing. -->
# Review of the refrozen `SYM` (R1 in `RingRelation`, R2 in `curl_exact`)

**ACCEPT.** Both clauses are what the notes prove, in the conventions of `Defs.lean`. The direction in R2 is right and the opposite one would be false.
Nothing in the frozen files must change. One wording point is at the end. I did not check the notes' own estimates or their inputs.

**1. Diff and freeze.** With comments stripped, old and new `Defs.lean` differ only by the two conjuncts. `Root.lean` is byte-identical to the backup. Both match the frozen hashes.

**2a. R2, direction: right.**
- Convention: `rot (A, B)` acts on labels, with `A⁻¹`, `B⁻¹` on lower indices (`R_vector`). The second factor is the dotted one, and index 1 is `+`.
  For `D = !![1, t; 0, 1]`, row 1 of `D⁻¹` is `(0, 1)`: `+` stays, `-` goes to `- − t·+`. This is the raising direction (Curl §1: `[Σ₊, q] = q'`).
- Lean, on the actual definitions (`Curl.lean`): `SYM T` implies that `T.curl` is fixed by exactly this subgroup and that `diag(z, z⁻¹)` multiplies it by `z³`.
  The proof uses `R_vector`, `δbR` and the proved node `RotationCovariance`, not R2. `δb 0` has weight −1, so `LeftScalar 4 B` fits.
- Exact arithmetic on dotted spin 2 → 3/2 (`rep.py`): `δb 0 B₊₊₊₊` is a nonzero multiple of `C₊₊₊`. `B₊₊₊₊` has weight 4, is fixed by the upper subgroup and is moved by the lower one.
- By hand: in a finite-dimensional representation a vector fixed by the lower subgroup has weight ≤ 0. With weight 4 it is 0, so the curl would be 0. Curl's proof shows it is not.

**2b. R2, source.** Curl Theorem 1(a): left scalars of right weight 2 form a line in 𝒬₄, inside the one field of type (0,2). So `B` is its highest weight vector.
Part (c) gives `C = Q̄₋B_*` with `B_*` on this line. Complex `t` is covered, because the action is polynomial (`rot_poly`).

**2c. R1: right, for the sum only.** In the proof of Ring Theorem 2, `D_r` is the average over all of Spin(4), so both factors fix it. `D'_r = qY_r` is only known to be a left scalar of right weight 0.
Hence `q Y_r` alone need not be invariant, and R1 rightly does not claim it. With `E_s := (average of S.D) − q Y_s` the sum is the average, and `E_s = O(s^(1−ε'))`.
- The projection to neutral charge used there commutes with Spin(4), and its error goes into `E_s`. For `s` beyond the radius of the expansion take `Y_s = 0`; only `s ≤ 1` is bounded.
- Invariance under SU(2)×SU(2) gives invariance under SL(2,ℂ)×SL(2,ℂ) by `rot_poly`.
- `rep.py` confirms the comment's reason: for a doublet `Y`, `q Y₊` is not invariant, and its invariant part is `½(q Y₊ − q' Y₋)`.

**3. Changed comments.** All agree with the cited text, except one sentence (see below).
- `euc`, index action: checked by hand and against Symmetry (4). Dimensions of the multiplet: Algebra Theorem 2, not 1.
- `ring`, `curl_exact`: Ring Theorem 2; Curl Theorem 1 and its proof; for the free curl, Ring §4 (`q⁰ tr b² = 0`).
- `condensate`: Sectors Theorem 4(b), MG Nonvanishing (1), MG Separated descent after (5).
- "Unchanged at 145d1c757": no file of OA or MG was modified between 0dbd0f4fe and 145d1c757; files were only added.

**4. Consistency and strength.** Both clauses concern only labels under finite-dimensional rotations. Neither mentions `H`, the spectrum or a state, so neither contains the gap.
The source's own `B_*`, `Y_r` and average satisfy them together with the older clauses, so they add no contradiction of their own. Consistency of all of `SYM` remains unproved, as `NOTES.md` §4 says.

**5. Build.** `lake build`: success, 127 jobs. `GoT.final` and the 51 proved nodes use only `propext`, `Classical.choice`, `Quot.sound` (`Ax.lean`). A text search of `GoT/` finds no `sorry`, `admit`, `axiom` or `native_decide`.
`GoT.final` still takes four unproved statements as hypotheses: `CurlBounded`, `CurlShellLimit`, `CurlVacuum`, `LimitsToSmall`. The two source checkers (Curl, Ring) pass.

**Wording, not blocking.**
- `stress_charge` comment, "No note writes that step out": MG Sector §2 does write the Jacobi argument for all fields, from Operators (8), (9) and Stress (9). Only the radius `2ρ + τ` is not stated there.
  A correction changes the hash of `Defs.lean`, so leave it for the next freeze.

Reviewer: Claude Opus 5.6, the same model family as the notes and the change.
