# Scope review of open-region locality and generated observables

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT abd2fd99a9dcac95a9319d391e8c762b8edcf13d

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the six additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `cfa7ff2a7851d8e1b214dc0a2b915fa407e7e0bb` through
[`abd2fd99a9dcac95a9319d391e8c762b8edcf13d`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/abd2fd99a9dcac95a9319d391e8c762b8edcf13d),
tree `e08ed3971eca3a17f5ab0e7da398b3a7f220c1bd`,
`XuGap` subtree `656175e863fc0c571f2b3e62c75bcd4bd72fa861`.
All feed `AmbientGap`. I matched all 18 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices C.1 and D.2, especially TeX lines
1203–1213, 1708–1722 and 1975–2002, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [BoundedParity](XuGap/BoundedParity.lean) | `546e3e2330e1ddb54c167084e756ae3defc2203e` |
| [AmbientNet](XuGap/AmbientNet.lean) | `3b791c546b38c732a04f5f2627c53d006cab8524` |
| [AmbientSmear](XuGap/AmbientSmear.lean) | `141a607369e9ce638b4d3df00850b24249e5b9bd` |
| [AmbientTwist](XuGap/AmbientTwist.lean) | `1c2f55a97fff98f226e4c41906c9788f6345ee0e` |
| [AmbientCausality](XuGap/AmbientCausality.lean) | `e0fbbb6b8372e511e60508072ef55c373d6b6857` |
| [AmbientGap](XuGap/AmbientGap.lean) | `54e548a69ce6d7957839f141d999f0a729344d59` |

## Locality on closed graphs

`AmbientNet` supplies isotone, grading-invariant, bicommutant-closed
star algebras on open regions. It assumes graded locality for their
homogeneous bounded elements. Affiliation means that every bounded
operator in the commutant preserves the closed smear graph in each
open neighborhood of its support. The commutant is adjoint-closed,
so both graph conditions hold. Bicommutant closure then puts every
bounded observation of a single smear in the ambient algebra.

The strict spacelike inequality is open. The tube lemma gives
spacelike neighborhoods for each pair of compact supports separately.
No common margin for entire regions is needed. For remote $Y$, the
even part and $\Gamma Y_{\rm odd}$ commute with the first algebra.
The odd-odd sign cancels the sign from moving the parity involution
$\Gamma$ through an odd operator. The twist only needs to belong to
the commutant.

Applying this argument to each smear gives both graph conditions for
these two operators throughout the first generating family. An even
generated observation $X$ commutes with both and with $\Gamma$, hence
with $Y$. The earlier graph projection argument recovers graph
commutation of $X$ and its adjoint with each remote generator.
`bounded_iff_operator` yields `BoundedLocality` for the generated
algebras, with the first observation even and the other arbitrary.
The proof requires no equality between the ambient and generated nets.

## Scope of the implication

`C.exhausts` requires one representative of each generating label
valid for all compact tests in its parity channel. The existing
`names.ward` uses the chart's four charge actions to place each
variation in the span of smears supported in the same region.
`gap_from_local_algebras` supplies this and `N.bounded` to
`gap_from_smooth_pole` on the same sector.

The bounded graded net, affiliation and field coverage remain inputs.
Core graded commutation alone does not justify this passage.
The smooth spectator and Ward data, spin and multiplet identities,
common expansion, pole and surface bounds and stress normalization
remain conditional as before.

Signed 2026-12-28 07:49 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
