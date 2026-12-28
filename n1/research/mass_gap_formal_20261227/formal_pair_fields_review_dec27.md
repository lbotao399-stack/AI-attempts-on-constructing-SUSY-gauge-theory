# Scope review of point approximations and separated pairs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. No H1 or lattice credit.**
I reviewed the 35 Lean additions from
`b45c0f62f380f05777b8501d4beb3f5b58ad8503` through
[`542e3c950650c22ba28af780adbd838af4314e7f`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/542e3c950650c22ba28af780adbd838af4314e7f),
tree `e32ded151cb885039237e6d7e979b60e72e819a8`,
`XuGap` subtree `f86ef41e36b439397591588af7fc8bd1f8fc02a9`.
All enter the import chain of `RegularSlice`. I matched all 102 unique
theorem reports to existing logs. Only `propext`, `Classical.choice`
and `Quot.sound` occurred. Clean replay is separate.

I compared [Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2)
Appendix C.1, TeX lines 1704–1768, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
with [README §4](README.md) and [the rubric](rubric.tsv).

| Source | Git blob |
|---|---|
| [PointApprox](XuGap/PointApprox.lean) | `1898877ada8d2883036ae22f48ee6dacd705d7fb` |
| [FieldApprox](XuGap/FieldApprox.lean) | `ad5650e3c8b0f401f0ac4f9a729b6d5459bd7454` |
| [PairCost](XuGap/PairCost.lean) | `c4b8b4e3022f4d5106f20562eb1eade73c0d5fdf` |
| [PairBand](XuGap/PairBand.lean) | `d0e3d4f753d28741e5585f68155400e8bdf4b55d` |
| [PairedApprox](XuGap/PairedApprox.lean) | `b8787370fb8d0c2540e2242efc82728120e3b78f` |
| [RegularSlice](XuGap/RegularSlice.lean) | `7354d95c2fc98ac35a2e285c6d650e1460e72b04` |

## Scope and limits

In a `ContinuumSector`, normalized compact spacetime smears converge
in norm on each positive external energy cut to the point compression.
The smooth core carries both the action and the formal adjoint.
`FieldApprox.localized` passes a real compact time average through the
output bands and obtains simultaneous local approximation of both
columns on each common input, enlarging the radius by the time support.

For two sites with $6(r+b.\mathrm{rOut})<\lVert y-x\rVert$, translation
and graded locality give exchange throughout the short window.
`PolynomialPair.identify` takes vector limits on both legs to identify
the equal-time corner of the full ordered product. The finite matrix
at fixed transfer cutoff allows the intermediate energy range to grow
without bound. `pairCost_exists` applies `SeparatedFields.bound` to
all scales and admissible pairs together. Given common growth data and
window, the norm tail at cut $1+j$ after $n$ extra dyadic steps is at
most $K(1+j)^k2^{-n}$. This proves convergence for the canonical limit
used by `PairCost.band` independently of the admissible approximation.

`RegularSlice.product` requires both translated supports inside the
output ball. It gives parity XOR, coherent positive real compressions
and common polynomial growth. Mollifier convergence is per scale and
cut. The starting index may depend on scale. Sharper input growth,
identification of the physical product forms, displacement and boost
laws, cap lifts and collision limits remain separate obligations.

Signed 2026-12-27 23:34 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
