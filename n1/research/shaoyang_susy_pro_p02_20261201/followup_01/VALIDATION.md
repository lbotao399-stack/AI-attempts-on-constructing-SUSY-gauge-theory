# FU01 validation and limits

All scientific commands used the existing authorized RDC macOS CPU
device, Python 3.14.7 and its standard library. No GPU, package
installation, new machine, keys or physical sampling was involved.

## Commands actually run in the final directory

Prefix P below is
n1/research/shaoyang_susy_pro_p02_20261201/followup_01.

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/verify_boundary_channels.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/verify_tilt_intertwiner.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/verify_signed_projected_channel.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/verify_finite_signed_interval.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/reviews/verify_fu01_review.py
```

Each exited zero and matched its saved JSON stdout in results/.

| Program | Exact check | Scope |
|---|---|---|
| Boundary channels | 16 Clifford relations, 96 source entries, 64 readout swaps, 32 labels and 1024 boundary/history pairs | Source identities and complete two-history cancellations |
| Tilt/source intertwiner | 3 Hermitian identities, 9 rectangular identities with 9 retained nonzero defects, 4 unitary shifts and N=36 auxiliary threshold witness | Auxiliary operator domain, not endpoint integration |
| Signed projected channel | 32 full-spinor readouts, 5 polynomial identities, 196 Gram cases, 3136 rational frequency-error vertices | Conditional interval arithmetic; no physical polarization data |
| Finite interval | Exact inherited rational threshold, N+3 monotonicity, complete source constants and common-scale error comparison | Strict full-measure outer interval; both signs remain possible |
| Separate reviewer | Independently implemented Clifford/readout identities, 81 cancellations, 4 rational optimization identities and sufficient margins | Independent finite algebra, no author-code import |

The tilt script deliberately reuses the boundary script's Clifford
definitions. Replays and reused definitions are not counted as
additional independent physical evidence.

Negative controls detect the omitted cancelling partner, wrong delta
sign, missing factor two, discarded mixed Gram terms, treating a mixed
ratio as a probability, and restricting a singular matrix's defect
only to its range. The last two are algebraic inference controls, not
physical gauge counterexamples.

The source norms and all-field identities are analytic proofs. The
actual positive EE-channel asymptotics import #207's pinned theorem.
The finite scripts do not reprove that theorem, evaluate the interacting
Haar integral or certify its numerical onset.

## Finite and eventual conclusions

- Exact source and replica-swap cancellations: every admitted N>=36.
- Strict outer intervals for full p* and delta*: every 3|N, N>=600006,
  using the old unchanged error envelope; both intervals contain zero.
- Positive EE-channel magnitude and its domination of E_P: eventual,
  with no supplied numerical onset.
- Conditional p and delta margins: only an admitted N with the explicit
  physical Gram, polarization and frequency-defect premises; then compare
  L_P>2E_P and L_D>2E_D in exactly the original normalization.
- The chosen norm-dominance hypothesis is a sufficient supplier, not a
  necessary or newly imposed milestone condition.

## Provenance and integration

sources.json binds two additional verbatim inputs, all 42 unchanged old
packet files and the unchanged shared index/discussion/coordination view.
The old replay also binds nine prior inputs, twelve protected files and
both old review records. New review bindings and the new manifest freeze
the added proof, programs and receipts. The final combined command is

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/replay.py
```

Only this follow-up directory is added. The user explicitly prohibited
shared-index edits, so no index regeneration or shared discussion append
is part of FU01. Any resulting index delta is left to main integration;
no passing index-update check is claimed. Existing coordination checks,
whitespace checks and publication readback are reported on PR #261.

The prior cross-model audit of 426a847a is historical. It is not presented
as review of this increment. The separate FU01 reviewer is explicitly
identified in reviews/REVIEW.md. No merge or score/ownership change is
performed.
