# Scope review of Euclidean word totality

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 8e715d86aac439c339a39bc19887075242ef2c1e

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the 11 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `3190a91e711327c1b91836a4814196307fabd5b3` through
[`8e715d86aac439c339a39bc19887075242ef2c1e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e715d86aac439c339a39bc19887075242ef2c1e),
tree `940bd3f303706abfe9d85d8d298c1cbdbb499295`,
`XuGap` subtree `7583114cee6b4314d6e06d60e744f581ddb27a9c`.
All feed `EuclideanSpectators`. The 31 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 1 and 8 and Appendices A.1 and C.1, especially TeX lines
151–160, 1203–1212, 1257–1266 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [BufferClock](XuGap/BufferClock.lean) | `126cc05874d268b3ef61f8e43b5f1e4097039c2b` |
| [BufferLog](XuGap/BufferLog.lean) | `9a9bb35bddead23127fedfdf6e598c741226e1cf` |
| [BufferPolynomial](XuGap/BufferPolynomial.lean) | `00b199ec89987964c5801931c6381fbd17a76f4a` |
| [BufferRamp](XuGap/BufferRamp.lean) | `e74d68b37a7681cfacc5ca29ceec96462ea25354` |
| [EuclideanInsert](XuGap/EuclideanInsert.lean) | `54deeaa3615c57c9a86eb11572b6809ef0abdc81` |
| [EuclideanSmear](XuGap/EuclideanSmear.lean) | `c559c139dd4d95dd4943db50d9d571dac1a6c918` |
| [EuclideanSpectators](XuGap/EuclideanSpectators.lean) | `192ded2cc0f81bb0229b73577c4270653d9226e2` |
| [EuclideanTotal](XuGap/EuclideanTotal.lean) | `ed5a89cd356f0fa3ce3a5d97ab66e6f7ab09fffa` |
| [EuclideanTranslate](XuGap/EuclideanTranslate.lean) | `7bf2b974a4fa09c669787383c529ae1d61a0125d` |
| [EuclideanWord](XuGap/EuclideanWord.lean) | `50174cfc7e905e861a77537d067a67f80cd76a87` |
| [StableSymbol](XuGap/StableSymbol.lean) | `7e8953687fe34a74a908c4f28d91d4e7b0a34a9a` |

## Totality

The letters are the step $B=e^{-H}$ and the bounded operators obtained
from the original time-zero forms with $B$ on both legs. The energy
bounds give the Riesz construction with the original order of the two
arguments. The empty word supplies the vacuum. The closed word span
is stable under every letter and its orthogonal complement is stable
under the self-adjoint step.

Polynomial approximation on $[0,1]$ gives continuous functions of $B$.
The ramps retain equality at each closed cutoff. The truncated logarithm
recovers the energy capped at the cutoff on the forward spectrum.
Bounded pointwise convergence gives strong convergence to real time
translations on both subspaces. Inverse damping is used only with a
fixed upper energy cut.

Translating by minus the time coordinate gives an allowed equal-time
letter. Consequently the damped matrix element between the two
subspaces vanishes. Inverting on finite cuts and exhausting both
smooth arguments gives zero for the original form. Integration and
a separate Hilbert norm exhaustion of the orthogonal vector show
that compact smears preserve the word span closure on smooth inputs.
Induction now includes every physical compact-smear word. Cyclicity
gives `ContinuumSector.euclidean_total` in Hilbert norm. All field
labels are allowed, including odd ones. No interchange of odd letters
or assumption of a bounded undamped point operator enters.

## Physical interpretation

`EuclideanSpectators.read` requires the one-point observations to
include the buffered matrix elements of each ordered pair of these
words. Given that identification, `exterior` supplies the required
total family. `detect` uses the earlier extension from a total set,
parity projection, real compact test coverage and the point multiplet's
smear detection. This identifies fields in the original chart.

The density argument uses the physical spectrum, field energy bounds,
translations and cyclicity. It does not construct the separated
two-site Euclidean continuation or establish its Ward identities
or remainder bounds. The one-point identification and these further
inputs must refer to the same sector.

Signed 2026-12-28 06:17 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
