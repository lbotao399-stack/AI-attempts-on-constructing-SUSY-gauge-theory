# Scope review of the ordered Wilson expansion and sector gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 13 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `172702a11a951a5250df6b1cd483b95bfb9fd8b6` through
[`0c2761a2c07c3b248668ff091739ea95c6c37934`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0c2761a2c07c3b248668ff091739ea95c6c37934),
tree `aef7860077a2ef089ffea8aa2c06cd331271d345`,
`XuGap` subtree `adfbda961ed375e8c89d6c8094664fdc40785cee`.
All feed `WilsonGap`. The 27 distinct theorem names and axiom requests
match the supplied direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4, 5 and 8 and Appendices B.2–B.3 and C.1, especially TeX lines
799–847, 868–920, 1203–1213, 1608–1623, 1634–1702 and 1718–1721, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [CartesianSlot](XuGap/CartesianSlot.lean) | `c9642cc72815f451746fc68f5bda3ed97ad85f7c` |
| [OrbitalContraction](XuGap/OrbitalContraction.lean) | `21492411e17a9ab4cdccc5ac2a88808735e67ab2` |
| [ReturnWeights](XuGap/ReturnWeights.lean) | `30ddd674126ab6203b2a1256a428f3eb9cebf70f` |
| [WilsonAction](XuGap/WilsonAction.lean) | `4e189d175e37f6f58d0746747b43a5a72ad282bb` |
| [WilsonBoost](XuGap/WilsonBoost.lean) | `98ccf50ce0f6819f1982b2bb3565154a153cddf1` |
| [WilsonEven](XuGap/WilsonEven.lean) | `8f37ca3b13140b5d649c4f0eaa134b9af5bc6c66` |
| [WilsonGap](XuGap/WilsonGap.lean) | `fab0107aab4ef2c71623a6df9e263717245e832a` |
| [WilsonIdentity](XuGap/WilsonIdentity.lean) | `8f70103c69793527bc71f2d6ee44a350ff12c1d4` |
| [WilsonInsertion](XuGap/WilsonInsertion.lean) | `3ca3f6f5e5fe629fc89853ceed46edfdabb9ad8f` |
| [WilsonSheet](XuGap/WilsonSheet.lean) | `99902251e053dc89b930ef8d9f64fa00790d4568` |
| [WilsonSlot](XuGap/WilsonSlot.lean) | `1a632bc6b3933868e80ad12f0a7f4044912c3bd0` |
| [WilsonStabilizer](XuGap/WilsonStabilizer.lean) | `d9c3d1a6c01c678a36b6bad4e82380faeefb5a1f` |
| [WilsonWeight](XuGap/WilsonWeight.lean) | `124bb545705d2a7a7226221ca244eec7ce887578` |

## Mean and physical ray

`WilsonIdentity` assumes the SU(2) relation for the common finite part of
the constant scalar mode, with the reference dotted charge, the identity
field and the nonzero square of the sector vacuum mean of the anomaly
scalar. `OrderedOPE.collision` identifies this term with the tested
spherical mean. The polarized mean insertion adds both orders, giving
twice the scalar coefficient at $S$. The left Cartan derivative kills $S$
by the scalar Casimir law. `OrderedOPE.read_ray` recombines the same
mean and directional coefficients in both orders. `OrderedOPE.trace`
retains the supplied physical remainder and weight on every positive cut.

## Parity and boost

The curl velocity is even by membership in the curl space and the
earlier power bound using `CapLift`. Both odd signs cancel in the
one-form and current product. The ordered difference for the curl and
scalar and the ordered sum for the two odd fields survive unchanged.
The transformed velocity argument uses the position matrix. Expanding
that argument in Cartesian axes gives precisely the row contracted by
`OrbitalLift.shift` in each order. The weights add to $2+0$ and
$1/2+3/2$, giving the factor $e^{2t}$. The fixed transverse evaluation
and identical mode coordinates give the required stabilizer, including
the adjoint intertwining law.

## Remaining premises

`MultipletChart.gap_of_ordered_expansion` gives one $e>0$ with
$HP_e=0$, a vacuum-line cut and invariant mass squared at least $e^2$
on nonzero joint support. The primitive's angular equation and weight
are derived. Signed external transfers and the weak angular translation
law remain inputs.

`WilsonAction` requires exact grading and Lorentz covariance coefficient
by coefficient on all point labels, plus the constant-mode Cartan rule.
The weak estimates on selected words alone cannot supply this extension.
The common covariant table, harmonic lift, weighted physical trace,
radial primitive and two basis gradient expansions need justification.
The chiral and local cohomology identities, tensor representations,
spin and rotation lifts, real smears and adjoints, stress normalization,
locality and Ward data must all apply on the same sector. Neither the
reduction of every premise to section 8 nor a construction of that
theory is certified here.

Signed 2026-12-28 04:22 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
