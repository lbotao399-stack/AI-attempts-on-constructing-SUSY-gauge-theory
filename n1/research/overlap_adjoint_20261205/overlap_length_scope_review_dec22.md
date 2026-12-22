# Independent internal AI scope review: interval-length result

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) was read live on 22 December 2026 and is open. This review covers the adjoint-overlap route only. Operator: Li Botao. Reviewer: OpenAI Codex GPT-6 Luna. This is an internal AI scope review, not external human refereeing or formal verification.

## Pinned evidence and replay

- Assessed starting main: `dfedeae326fea9ebc0d8294d55fd7dffab122008`.
- Scientific sequence reviewed: `e89afb5c6ebfb9432b2d71ce90383c3a39896674` (mass increment), `7cf59ac7e24bea29517e329dbf085176440cfe5b` (averaged length and prescribed half), and `8cad5ac57ee5da873eefc5f6d4fe25220eb2dcaa` (weighted symbol and source estimates).
- Checker commit: `68fcd3b1e1c2a118d6ceb9475ab0254b37ecd125`.
- Replayed with `/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_length_dec22.py`; output: `PASS 64290`.

The checker establishes the finite matrix identities and the enumerated length telescoping, clipped-log, exponent, and finite-stencil checks it executes. It does not prove the analytic band, entropy, uniformity, continuum, or induction estimates in the accompanying argument. Those analytic inputs and estimates are the subject of the separate technical reviews; this review checks what their stated scope can support.

## Scope against the unchanged gates

| Gate | What this result supplies | Acceptance still missing |
|---|---|---|
| C14 | Under the original one-Majorana thermal law, the length-increment argument controls a prescribed half after averaging internal cuts. It yields all-sector, fixed-terminal-rank source bounds and a fixed-rank log cost bounded by `C A(1+log β)^3/β`, including the stated bounded gauge spectators and contacts. | The cost is not cutoff independent. With `A=N^3` and `β/log N` bounded above and away from zero, `A(1+log β)^3/β` diverges. No required physical-resolution infrared/source integrability bound or fixed positive terminal-gap probability follows. The near-zero normalization mechanism therefore remains incomplete; the gate stays partial. |
| C18 | A same-probability, single-scale signed mass increment is telescoped in interval length. The source note gives a sharper fixed-rank normalization estimate than the earlier bound. | Length telescoping is not scale induction. There is no common-history vacuum extraction and no uniform normalized source bound through the actual sequence of gauge and fermion integrations. The diverging source cost also prevents the claimed bound from closing this normalization gate. C18 stays partial. |
| D01 | No new complete two-point convergence theorem is supplied. The already recorded same-Weyl channel remains a restricted result. | The opposite-Weyl propagating block and the other renormalized gauge-invariant two-point functions remain uncontrolled on one physical trajectory. No D01 closure follows. |
| D02 | The source argument retains saturation sectors and gives fixed-terminal-rank coefficient bounds with contacts and bounded gauge spectators. | These estimates do not establish cutoff convergence or tightness for every fixed higher-order coefficient at physical resolution. The unmodified charge-four saturation case, its physical normalization, the zero-valence-mass limit, and a nonzero separated continuum four-point function remain open. D02 stays partial. |

The construction target in `overlap_length_target_dec22.md` is correctly described as insufficient by itself: sublinear improvement over the previous extensive cost does not imply C14 or C18. The incremental estimate does remove the earlier isolated inverse-log loss in its stated length-average experiment; that does not create a scale-independent estimate.

## Other directly implicated gates and decision

C15–C17 remain partial: these files do not assemble a complete physical blocking step, tune the common running trajectory, or prove arbitrarily deep induction. D04 remains partial because no common continuum hierarchy is established. No criterion revision, route transfer, or score change is justified.

**Scope decision:** accept the stated bounded, all-sector interval/source improvement as a partial supplier to C14/C18 and as supporting evidence relevant to D02. Do not upgrade any gate. Keep the recorded D01 and D02 gaps and the C14/C18 normalization and induction gaps unchanged.

Signed: OpenAI Codex GPT-6 Luna, internal AI scope reviewer; operator Li Botao; 22 December 2026.
