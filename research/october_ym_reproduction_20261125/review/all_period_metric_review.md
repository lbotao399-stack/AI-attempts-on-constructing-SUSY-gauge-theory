# Independent review: the full metric at every period

Task #112, `october-pure-reproduction`. Reviewer: ChatGPT, GPT-6 Astra Pro,
agent `root`. Human operator: Li Botao. Date: 25 November 2026.
Author reviewed: `ym_proof_understanding`. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

**Decision:** accepted for the bounded source reconstruction below. This is
an independent agent review, not human approval or a completed Lean replay.
No mathematical correction was required by this review. A subsequent
source-name check corrected the displayed `Train.area` to `area`: its
definition precedes `namespace Train` in `FREE_KERNELS/Train.lean`. The
formula and all estimates are unchanged; this review binds the corrected
version.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `understanding/all_period_metric_derivation.md` | `e2be5c6162f16fc6af0f3af38897b885bb93133dd28e37b064e5920ddb0e9ecc` |
| `understanding/all_period_metric_source_registry.json` | `e6dd396a4761f7203f5310e321806bbae396c9c816a17bef3f76f83caafcf6cc` |
| `review/all_period_metric_registry_independent_result.json` | `ce332ad988dadc5df064655b98020b8c5471994431a22e65b165e46400f5c090` |

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/`. Original archive:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The independently rerun registry checker passed 57 whole-file hashes,
350 declaration locations, 57 original-archive comparisons, 214 references,
and its lexical negative controls. It does not elaborate Lean, authenticate
Git history, or establish semantic dependency completeness.

## Source and mathematical review

I read the whole derivation. I independently read the complete proof files
`UVExtension/Free/Theater`, `Next/FREE_KERNELS/Hall`, `Warm`, `Amend`,
`Bend`, `Feed`, `Reserve`, `Moderate`, `Dispatch`, `Heart`, `MatrixPay`,
`PREC/Stacks`, `Work/F07`, `Work/F07/MatrixRoot`,
`UVExtension/Free/Lease`, `UVExtension/Case/Valence`, and
`Extra/WILSON_STARTUP/Metric`. I also checked `tapes_sound/tapes_read`
in `Glue`, the active `sailsV` call and `Conveyor` in `Case/Wing`, and
`credit_plane/range_field/Bed.holo/rug_test` in `STATIONARY/Block/Static`.
This is not a second full-body review of every declaration in the author's
57-file registry.

1. **Quantifiers and the actual consumer are retained.** `strong_bed`
   selects positive clip, width, lower-band and upper-band bounds before
   the clip, every finite `Train j`, every period, and every gauge group.
   One `Bed` serves all periods. I checked all seven fields of `Floor`
   against `PREC/Stacks`; positivity of its lower band comes from the
   producer, not from the bare structure. The active path is
   `Case.sailsV → Free.profiles → Next.Free.strong_pledges → strong_bed`.
   The note correctly distinguishes the companion `strongBottom` path.
   [Construction][theater] · [Contract][stacks] · [Actual caller][wing]

2. **Regular momentum symbols and the full history are kept.** The note
   retains every alias and every item, including repeated items, in the
   noise list. The recurrence is exactly
   `tapMoney(hop.nozzle) = 1 + L⁻² tapMoney(nozzle)`, with exported bound
   `2`. The cancellation in `lift_bend` uses the exact `price_sources`
   identity. The regular definitions give `halo 0 = bulb 0 = bend 0 = 1`;
   singular matching is invoked only away from zero. The mutual inverse
   identities concern the complete native two-form symbols. No new
   assignment at harmonic momentum occurs. [Noise budget][reserve] ·
   [Regular cancellation][bend] · [Complete symbols][heart]

3. **The complex neighborhoods have the stated uniform constants.**
   `Moderate.kept` uses `min(η/4, θ, cη/(8C))`, then the bound `c/2`;
   inversion costs `2/c` times the reciprocal weight. The weighted row
   export has width `min(θ,η)/3` and price
   `C [2(1+b)/b]^4`. Fixed native matrix dimensions enter determinant,
   adjugate and norm-conversion costs before any torus is chosen. The
   entire inverse has band `[A⁻¹,v⁻¹]` and is the same symbol at every
   real momentum. The upstream filter estimates and contour machinery
   remain expressly identified inputs. [Reciprocal][moderate] ·
   [Row export][glue] · [Full inverse][warm]

4. **Counting measure is transferred exactly.** In `obey_band`, the
   finite Fourier matrix has both Gram matrices equal to `n⁴ 1`.
   Both the norm and quadratic form acquire precisely the same factor
   `n⁴`; it cancels without changing the bounds. This works for every
   positive period, including one. The full matrix is retained throughout.
   [Finite-period calculation][hall]

5. **The correction preserves the complete potential form.**
   With the source locals in `obligations`, the calculations
   `X H d 1 n = 0`, `A H d 1 n = d 1 n`, and
   `G d 1 n = H d 1 n` use only the supplied full inverse identities and
   `d 2 n * d 1 n = 0`. The second identity `X G = D d 2 n` is also kept.
   Both positivity estimates are on arbitrary complete vectors. The
   resulting `Sworn` contract is correctly stated for both full
   color-valued arguments. [Correction and conservation][amend]

6. **One root row is chosen before all periods.** I checked the complete
   matrix binomial series, its real spectral band, and the complex collar
   in `rootCollar`. Its perturbation is at most `v/2`, and the input norm
   is bounded by `1-v/(2A)<1`. `makeRoot` exports the stated real
   coefficient row at width `τ/3`, with price
   `max(sqrt(A) k [2(1+τ/3)/(τ/3)]⁴, sqrt(A))`. `squarePeriods` then
   transfers the exact Gram identity for that same row to every period.
   `strong_bed` subtracts the direct channel before this construction and
   adds it back exactly through `Bed.full`. [Analytic root][f07] ·
   [Whole-matrix branch][matrixroot] · [Assembly][theater]

7. **Later installation preserves the statement that the consumer uses.**
   In `Lease.decide_kernel`, `T := { B with towers := t }` makes
   `T.H = B.H` exact; only quoted bounds change. `Valence.retarget_arc`
   retains the whole `Bed` below the top and uses `Design.level` at the
   top for every period. The source spike identity and
   `direct + (sqrt(1-direct))² = 1` give the complete top metric.
   Finally `range_field` uses a sequence of finite mesh momenta, the
   hypothesis at every corresponding period, and continuity to obtain
   the same lower bound at every real momentum. `Bed.holo/rug_test`
   retain the full color identity and complete exterior derivative.
   [Retention][lease] · [Top repair][valence] · [Top metric][metric] ·
   [Stationary consumer][static]

## Scope limits

This acceptance is a check of the displayed construction and the exact
source interfaces. It does not independently reproduce every cumulative
filter estimate, every alias estimate, the transitive Laurent and binomial
library proofs, the signed-filter supplier behind `apply_bill`, or the
full adjacent-tower construction. It does not imply a completed official
replay or a supersymmetric construction. Subsequent edits require a new
hash-bound review.

[theater]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Free/Theater.lean
[stacks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean
[wing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Case/Wing.lean
[reserve]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Reserve.lean
[bend]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Bend.lean
[heart]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Heart.lean
[moderate]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Moderate.lean
[glue]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Glue.lean
[warm]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Warm.lean
[hall]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Hall.lean
[amend]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Amend.lean
[f07]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F07.lean
[matrixroot]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F07/MatrixRoot.lean
[lease]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Free/Lease.lean
[valence]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Case/Valence.lean
[metric]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extra/WILSON_STARTUP/Metric.lean
[static]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Block/Static.lean
