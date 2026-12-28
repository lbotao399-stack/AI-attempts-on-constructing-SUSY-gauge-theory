# Scope review of smooth exterior tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 44ab6794cc3817a0662e326fc5b91469d15c2a48

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the three additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `cd03dbecf293f22ac19334cfa6e7623235fe5f0c` through
[`44ab6794cc3817a0662e326fc5b91469d15c2a48`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/44ab6794cc3817a0662e326fc5b91469d15c2a48),
tree `6f8a3276ce8fc2a2f5f471afe20cc80fe13b6b72`,
`XuGap` subtree `9599768f39ee154b2093cfa2c5b745beb9ca4140`.
All feed `SmoothPoleGap`. The five distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices A.1, B.3 and C.1, especially TeX lines
1203–1212, 1257–1267, 1634–1652 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [WordBump](XuGap/WordBump.lean) | `9a4f066fbaae4ddd56a6f5c93b82c2d343c8ca4b` |
| [SmoothSpectators](XuGap/SmoothSpectators.lean) | `e60ac5d056e885ef57789ab5070d75a7ada47e94` |
| [SmoothPoleGap](XuGap/SmoothPoleGap.lean) | `1d716425ff1050cbbc3ee9afeaf17d6245ac7f09` |

## Detection

Each exterior insertion contributes four real displacement variables
across the ordered bra and ket words. Free time steps contribute none.
The argument includes the zero-dimensional case. For each word pair,
`SmoothSpectators` assumes joint continuity for every central field on
one positive-radius ball and identifies the center with the original
buffered word matrix element.

The normalized nonnegative bumps have closed support of radius
$1/(j+1)$, eventually strictly inside this ball. `wordBump_average`
proves integrability of the product there by compact support and
continuity, then bounds the mean difference by local oscillation.
Values outside the ball are immaterial.

Each smooth real compact test with support inside the ball has one
probe valid for every central field. Applying the same probe to two
fields with equal observations gives eventual equality of their
averages. Uniqueness of the two limits gives `buffered_eq`. Word
totality, `total_ext` and `point_ext` then give detection using parity
and the chart's real test coverage. Only detection uses this limit.
No Ward identity or remainder bound passes through it.

## Scope of the gap implication

`gap_from_smooth_pole` calls `gap_from_angular_integrals` directly.
The collision list passes through `PoleOrbit.powers.uniform` and
`PolynomialRows.errors.power` using compatibility and the common
space for each probe orbit. The axes and slot action come from
`euclideanFlows_axes` and `cov.slots`. This needs no point masses
among the probes and no uniform bound as a bump shrinks.

The actual separated neighborhoods, joint continuity, center and
smearing identities still require physical realization. The abstract
index type may include further probes. The separated Ward laws,
rotation and test-space data, pole powers and spacelike remainders
for the same Wilson table, spin and multiplet identities, locality,
adjoint and stress normalization remain hypotheses in the same sector.

Signed 2026-12-28 06:27 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
