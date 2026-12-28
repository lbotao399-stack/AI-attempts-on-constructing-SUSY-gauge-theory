# Scope review of dotted recovery and finite tensor windows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT a75dd56f8084e080d31516743e5eed67c83d584f

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the six additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `387395c79a1cc48217fe426c9b9bea43cc210e46` through
[`a75dd56f8084e080d31516743e5eed67c83d584f`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a75dd56f8084e080d31516743e5eed67c83d584f),
tree `0a5e184b00c6c5cbbeaad35fdd945c2534a18040`,
`XuGap` subtree `d0af0064bbf9f8315ea69d6f573cb255152fdbfa`.
All feed `WindowAction`. I matched 15 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3, 5 and 8 and Appendices A.1 and B.3, especially TeX
lines 701–710, 897–918, 1203–1212, 1242–1267 and 1669–1697, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ColumnLaw](XuGap/ColumnLaw.lean) | `687610b717dc42c380e9c6b81ed62d52e62e8148` |
| [ColumnSum](XuGap/ColumnSum.lean) | `b9290eafd491384a8901f4c5b2c3474d4ed51980` |
| [SlotColumn](XuGap/SlotColumn.lean) | `4b1f81ac36b2b15bc61c1c755c06ff306e46aa38` |
| [TensorContent](XuGap/TensorContent.lean) | `e88d0f02e08c2789030e93c2c2582315dfc7dbb5` |
| [TensorWindow](XuGap/TensorWindow.lean) | `abf5560208d77749f057ef4e24add6cf86085b78` |
| [WindowAction](XuGap/WindowAction.lean) | `b6f0049909fc6a3d6150932382365d0b01d8c176` |

## Recovery

A selected column has undotted degree zero, prescribed dotted
degree and component, and odd parity. It returns the inclusion
of the entire copy. Every other column is zero. Extending linearly
preserves the dotted intertwining law, odd parity and prescribed
right spin eigenvalue, even with repeated copies.

The left kernel and oddness restrict every supported coefficient to
eligible copies. The cutoff is one plus the largest dotted degree
in the finite support of the field, which also works for empty
support. Every higher cutoff recovers each basis component once.
`TensorLaw.content` thus supplies `DottedContent` for the earlier
left Casimir given the same tensor law and Cartan identification.
The cutoff can depend on the field.

## Compression and physical limits

The injective finite labeling and `full` select all components of
each retained copy. Reading after restoration gives the slot identity.
Restoring after reading gives the diagonal mask on the original field
space. This mask commutes with the physical Lorentz action, parity and
the left generators. Hence `TensorWindow.action` gives the required
`TensorReadout` by compression. This argument does not require the
supercharges to preserve the window.

The choice of window remains an input. The physical application must
justify the common expansion on the needed fields and both orders
with these same slots. Real Spin(4) covariance still requires the
two independent Euclidean spin factors, the position action in the
chosen Wick coordinates and covariance of the truncated sum on all
retained input pairs. The continued action must agree with the
Lorentz action, and the left circle must differentiate to the same
Cartan with its normalization. The exterior probe pullbacks and
spacelike remainder estimates are separate requirements.

Signed 2026-12-28 08:10 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
