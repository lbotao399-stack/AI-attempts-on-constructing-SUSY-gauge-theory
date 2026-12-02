# Opposite-cut refitting with the original Ward pairing

2 December 2026. Task `cliff40-16`, Issue 150, Wilson–Majorana B08.3.3.
Human operator: Li Botao. Research and internal reviews: OpenAI ChatGPT,
GPT-6 Astra Pro, with individual authors and reviewers identified below.
Scientific input: `b598450bd1cd74a22597e4b5b17528f2383b9962`.
Publication parent: `36a8350b928c93aa84a1be1c319dff7405d2d341`.
Current instruction source: `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The existing branch and PR292 continue the same owned task.

**Result.** The complete heavy residual can be refitted at the opposite
norm cut while preserving the original Ward pairing exactly. The new
coefficient includes a cross-slope term from the original frozen weight.
The compact reference tests improve strictly. The new signed density
form and complex/weighted magnetic contraction specify what survives
in the physical sources. The interacting negative numerator remains
unproved. **Reviewed score: `1012/25=40.48`; new credit: zero.**

Throughout the physical application,

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3.
\]

The original weight remains
`G_+(t) I + (partial_0^c c_1(t)) gamma_0`. Positive-norm comparisons
state the original slope hypothesis explicitly. Every original gauge
variable, Majorana mode, spinor output, source contact and independent
Ward history is retained. Opposite changes of the two norm cuts do not
change the physical Ward clock.

## Inherited results and concurrent preservation

The [PR268 opposite-cut note][opposite] already supplies the scalar
opposite-cut Cauchy construction. The [full null-reader theorem][null]
supplies the original cancellation and same-cut determinant identity.
They are used with their stated complete-source hypotheses.

Concurrent parent `36a8350` supplies the [real colour–fermion
contraction][contraction] and [spectral leakage bounds][leakage], including
the real scalar CAR square, coefficient sixteen, sharp centered density
constant, and full heavy/spatial cancellation. Those are inherited,
with no repeated contribution credit. All seventeen concurrent files
are preserved. The new proofs identify their mathematical extensions
explicitly.

The November normalization discipline is read directly from
[Calibration.lean][calibration], `SourceRead.TaperHol.test` (lines 99–105)
and `Calibration.Transported` (lines 167–171), at its immutable commit.
Marked and unmarked densities stay on the same history. No QCD
critical-mass theorem or numerical Majorana comparison constant is
imported from that definition.

## New calculations

| Calculation | New result | Exact remaining limitation |
|---|---|---|
| [Full opposite-cut refit](full_opposite_cut_refit.md) | Complete frozen-weight minimizing coefficient, mandatory cross-slope, three-term determinant formula and exact refitting gain. Opposite shifts preserve the original Ward pairing. | The resulting physical Cauchy product is not proved small at the prescribed coupling. A further cut operator requires its own ordered adjoint-null condition. |
| [Signed density pairing](centered_complete_density_pairing.md) | Positive full-spinor factorization and a negative electric self-pair, retaining the complete magnetic derivative cross form; exact opposite-cut placement. | Restoring the full heavy prefactor gives operator norm between one and four thirds. The inherited small centered-force constant does not absorb the complete residual. |
| [Complex and weighted contraction](complete_magnetic_contraction.md) | Exact weighted occupation spectrum and full multiplicities; sharp doubled bound for arbitrary complex curvature; specified-cut outer-form comparison. | The added primitive has an additional output factor. Physical electric normalization costs `beta^2`; the resulting explicit certificate exceeds `1664 (log beta)^2` whenever applicable. It cannot prove the desired smallness. |
| [Complete compact tests](compact_opposite_cut_test.md) | Exact strict improvement at periods 36 and 96, with opposite-cut refitting and the original Ward pairing fixed. | Two complete compact-reference calculations, not the interacting integral or a new all-period theorem. |

The compact tests compare the squared Cauchy product divided by the
square of the original derivative squared norm. All endpoints below
have denominator `10^12`:

| Period | Original clock | Reader cut | Residual cut | Equal-cut enclosure | Opposite-cut enclosure |
|---|---:|---:|---:|---|---|
| 36 | 12 | 11 | 13 | `[397285775930,397285775931]/10^12` | `[380225993217,380225993218]/10^12` |
| 96 | 32 | 28 | 36 | `[105748528517,105748528518]/10^12` | `[95548128558,95548128563]/10^12` |

Each computation sums every spatial mode, all four fermion/photon
orientations, both original reader eigenvalues, and the complete
compact zero covariance. Its fitted coefficient retains the nonzero
cross-slope and every electric/magnetic interference term.

## Verification and attribution

The three algebraic author verifiers execute `12447+3145+368=15960`
exact assertions. Those counts include supporting inherited identities
and source-integrity checks; they are not counts of new theorems.
The compact verifier executes the two complete period calculations.
Each primary result has a distinct internal AI mathematical review,
fresh immutable source checks, and a replay record.

| Primary author | Calculation | Distinct review |
|---|---|---|
| `/root/transverse_identity` | Full opposite-cut refit | `/root`, [review](opposite_refit_independent_review.md) |
| `/root/transverse_density` | Signed density pairing | `/root/transverse_identity`, [review](centered_density_independent_review.md) |
| `/root/transverse_bound` | Complex and weighted contraction | `/root/transverse_identity`, [review](magnetic_contraction_independent_review.md) |
| `/root` | Compact opposite-cut test | `/root/transverse_density`, [review](compact_opposite_independent_review.md) |

The identity reviewer contributed the restored-prefactor diagnostic
in the density note and the physical-certificate diagnostic in the
contraction note. Those two contributions are independently checked
by `/root` in the [scope and integration review](opposite_cut_scope_review.md),
and are not presented as that reviewer's independent checks of their
own additions.

Run each adjacent verifier with its declared immutable source cache.
The proof notes give the exact commands. The source manifests pin the
complete input bytes, SHA-256 hashes and Git blobs; the primary and
review receipts bind the final files. No full interacting Haar
quadrature or proof-assistant build was executed. The index generator
and publication preservation audit concern repository consistency.

## Remaining scoring requirement

The opposite-cut identity retains the original numerator exactly.
It does not supply the full interacting comparison needed to conclude

\[
P_N\!\left(-\frac12,4\log N\right)<0
\qquad(3\mid N,\ N\ge36).
\]

The frozen B08.3.3 criterion requires that actual complete sign, or a
proved equivalent original tuning construction. The compact gains,
source refitting and additional outer-cut bounds do not discharge it.
The ledger, assessment, criterion weights and previously earned
supplier credit remain unchanged.

[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7173d3e10f20a3a8eb6522084cb1901fc5aaf7cb/n1/research/openai_november_reproduction_20261201/ward_mass/WARD_OPPOSITE_CUT_QUOTIENT.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[contraction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/36a8350b928c93aa84a1be1c319dff7405d2d341/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[leakage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/36a8350b928c93aa84a1be1c319dff7405d2d341/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/spectral_transport_leakage.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
