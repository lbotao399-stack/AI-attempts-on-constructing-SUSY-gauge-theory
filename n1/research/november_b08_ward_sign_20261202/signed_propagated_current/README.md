# Signed opposite-cut bounds from the original propagated current

2 December 2026. Human operator: Li Botao. Contributors: OpenAI ChatGPT,
GPT-6 Astra Pro, individually attributed below. Task `cliff40-16`,
[Issue 150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150),
[PR292](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/292).
Scientific input: `cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.
Instruction and canonical-main snapshot:
`496b64b7c802cf87e13431a8b22630ea45a352a2`.
The reviewed scoring pin remains
`6628e24b45b30b59b79c3093d7aa6bb2efc15138`.

Keep the original complete Wilson–Majorana problem:

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\]

The original Ward clock, weight, both thermal arcs, complete source
operators, all four spinor outputs, signed physical vacuum and the two
independent histories remain fixed. Every bound below states its actual
cut and source placement.

## New results

1. [Signed propagated-current bound](signed_propagated_current_bound.md).
   The entire centered derivative can be moved from the reader onto the
   complete heavy residual through explicit six-step representatives.
   The reader becomes the original propagated current acted on by the
   original Ward matrix. Two complete scalar current subtractions retain
   an exact signed center; their two-by-two Gram gives the remaining
   nonnegative reader and differentiated-source budgets. The bound is
   valid even when the original Ward matrix is singular or indefinite.
   The old positive-weight premise is not required. The physical
   differentiated-residual estimate is still missing.
2. [Native inward-current lower bound](inward_current_lower_bound.md).
   For every `t<=s<=N/2`, the signed null-subtraction coefficient satisfies

   \[
   \begin{aligned}
   &G_+(t)c_2(s)+(\partial_0^cc_1(t))c_1(s)\\
   &\quad\ge c_1(s)\partial_0^cc_1(s)+c_2(s)G_+(s)
     +c_2(N/2)G_+\bigl(N/2-(s-t)\bigr)>0.
   \end{aligned}
   \]

   Thus the complete complex scalar refit has a unique minimum at every
   inward cut, even without positivity of the full Ward matrix. This is
   an actual original-current theorem at the prescribed mass and coupling.
   It does not imply positivity of the derivative reading: the complete
   finite diagnostic gives that reading equal to `-(3825/256)W` with
   `W>0`, preserving both coherent orientations and a strict four-reader
   Gram. The diagnostic is not a Wilson gauge-field counterexample.
3. [Signed electric–magnetic current-cut form](signed_electric_magnetic_current_cut.md).
   The full canonical anticommutation relations cancel the identity-readout
   first-order term. All remaining curvature derivatives, creator-row
   derivatives and connection cubics obey the explicit complete bound
   `2^32 N^3/beta` times the literal propagated-current norm. The original
   gamma-zero readout has a nonzero first-order term, and a transfer
   between the two middles produces two retained commutators. This
   added even form is not identified with the odd Ward residual.
4. [Exact compact comparison](compact_signed_current_test.md).
   All modes and temporal orientations are included at periods 36 and
   96. Both signed certificates are below the original derivative form.
   At 96 the new normalized upper certificate is below `293/1000`,
   while the old positive-weight upper certificate is above `309/1000`:
   the improvement is strictly greater than `2/125`. At 36 the new
   certificate proves the compact sign but is weaker than the earlier
   one. These are two complete ordered-reference tests; they do not
   establish an interacting logarithmic-ray sign.

## Attribution and separate internal reviews

| Calculation | Authors | Separate reviewer |
|---|---|---|
| Signed current duality and bound | `/root/signed_pairing` | `/root/signed_current_form` |
| Inward current coefficient | `/root/signed_slope_bridge`; inward positivity independently found by `/root/signed_pairing`; `/root` independently derived the weaker midpoint-only consequence | `/root/signed_current_form` |
| Complete signed electric–magnetic form | `/root/signed_current_form`; `/root` proposed the signed anticommutator test | `/root/signed_pairing` |
| Complete compact tests | `/root` | `/root/signed_slope_bridge` |

These are separately attributed internal AI reviews, not external human
refereeing or proof-assistant certification. The reviews are
[signed current](signed_propagated_current_independent_review.md),
[inward coefficient](inward_current_independent_review.md),
[electric–magnetic form](current_form_independent_review.md), and
[compact comparison](compact_signed_independent_review.md).

The three primary algebraic verifiers execute
`11700+6005+4788=22493` exact assertions. The signed-current verifier
also replays `15360` inherited coherent-source convention assertions,
reported separately. All four primary receipts have separate full
replays using freshly verified immutable source blobs. Separately
written reviewer calculations and their exact counts are bound in the
review receipts and [publication validation](publication_validation.json).
The compact arithmetic uses outward rational intervals at 176 bits.

Each proof lists its actual command and source-cache requirements. The
cache is reconstructed from the immutable paths and hashes in each
adjacent source manifest; the cache itself is not part of the contribution.
The November donor remains the exact marked/unmarked same-history
normalization in `SourceRead.TaperHol.test` and `Calibration.Transported`
at `OpenAI-QCD-20261104`, commit
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`.

## Scoring boundary

The [coordinating scope audit](signed_current_scope_audit.md) applies the
unchanged B08.3.3 requirement. The complete signed interacting inequality

\[
P_N\!\left(-\frac12,4\log N\right)<0
\qquad(3\mid N,\ N\ge36)
\]

remains unproved. No numerical current-normalized bound on the complete
differentiated heavy residual has been supplied that closes this gate.
The new scalar positivity and signed outer-cut estimate are not assigned
duplicate or partial credit. **Canonical score remains
`1012/25=40.48`; requested score increase is not established.**

The publication preserves the concurrent negative-endpoint slope and
native-frame correction from `cd64048`, including its two updated source
proofs, and every earlier contribution. No score, criterion, ownership
or physical normalization file is changed.
