# R129 lift and compact form estimates: co-derivation and finite replay

D06 Issue #300 / evidence PR #303; original Wilson–Majorana, input `6dae6c35524a11a609d60122d2fede178a893c6c`. Human operator Renko6626. The score-review lane independently checked the **earlier** compressed estimate in `root_score_review129.md`. This lane contributed the borderline trace and fixed-profile pressure refinement to the later lift/form packets and authored the slice addendum. Accordingly **this receipt is not an independent review of those three sharpenings**. Native Dot only; no external human review.

* **Actual positive lift.** The uniform inverse is used only for the held-tag PR53/R87 operator. Twice expanding the positive shift gives a bounded covariant form sandwich without commuting the shift inverse past the Wilson Laplacian. In four dimensions the diagonal of the periodic scalar square resolvent costs at most a logarithm (the isolated zero-frequency term costs β²/N⁴). Weighted Hilbert–Schmidt Cauchy and AM–GM then charge the true second variation at most C min((1+log β)∥h∥₂²,∥h∥₁²). Local first marks are bounded by a constant. The resulting selected-mass log-MGF coefficient is O(β^1/3), while an unrestricted quadratic entropy estimate costs O(β) to respect the source-amplitude cube.
* **All-field compact law.** The form bound for the positive spectral weight is a sum over orthogonal bands; it requires no invertibility of the unlifted operator. The two-endpoint divided-difference formula and cyclic trace retain both form factors, giving C M₁²(1+log β)∥h∥₂², or O(β log²β) on the R78 schedule. A clipped dual is available. An unrestricted quadratic entropy price must account for β M₁, even at selected mass; Hessian control alone does not license an out-of-cube optimizer.
* **Pressure and averaging.** R96 controls the integral of the nonnegative pressure supplier on a strict enlarged interval. The maximal-function method gives O(β^4/3) in the per-mass coefficient average, not a pointwise price at every mass. For a single common profile keep the unmarked chessboard **upper bound** through the marked comparison; its own lower bound controls the normalization price in that step. Temporal shifts in the Taylor integral stay in the enlarged interval. This gives O(β^1/3) for the averaged pressure contribution before the appropriate fieldwise Hessian cost. It bounds the mean of individual centered log-MGFs, neither the log-MGF of a mixture nor an arbitrary mass-adaptive profile. No physical soft-band estimate or D06 closure follows.

## Frozen objects and test scope

| Object | Git blob |
|---|---|
| lift_score129.md | ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671 |
| form_score129.md | 7f630b3ed6b99ca34f00316c66350e5af64b871c |
| LiftScore129.lean | 3b4cc83c3c26d1909fda928c1a9578a8c71ea1e2 |
| FormScore129.lean | bf9de9c58a676da7fe24a27d19dfe7bb6421e239 |
| verify_lift_score129.py | ff677aa2a45599da3e5ea84a12c374bc6c328a56 |
| verify_form_score129.py | 7caafe9bfafd094c8f0a1b6ac03b075a5f0842c2 |
| verify_lift_form_review129.py | 1f9c1333152752a9b4ac110b8737256c87067c1f |
| slice_form129.md | 9aac4b2aeffd623a8d4f6cee8255ec06244d7d37 |
| verify_slice_form129.py | b3501def82bb27e83735e6b75c80931514f6641d |

Strict Lean replay of LiftScore129 and FormScore129 passed (four finite helpers each, standard axioms only). The lift and form author checkers passed, including 60 nonnormal Schur fixtures and 1616 constrained-dual fixtures, respectively. The distinct co-author checker passes 324 signed and positive curvature sandwich fixtures (68 negative kernels; 243 strict weighted traces), 35 periodic 4D square-resolvent shell sums, and 304 fixed-profile pressure spike integrals. The slice checker passes 1,150 cyclic Green recurrences, 18 exact 4D Parseval identities and 72 full-spatial support/Schur tests. These are finite arithmetic checks, not Lean proofs of the analytic statements.

For reproducibility: the original root checker pin `b4e9e1883edc86eedf1784327c58ef7c4ed78732` in the prior review is preserved. Its final replayable version is `9fa98dec26c5ba2b9a2e0953aa9e6065032ab438`; like the final lift checker it adds a nested search path for an unchanged source, not a changed test. The lift text now explicitly says that the unmarked term is bounded above; the slice note pins that final version.
