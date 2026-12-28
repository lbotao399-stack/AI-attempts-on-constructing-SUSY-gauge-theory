# Scope review of polynomial angular continuation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 22 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `714b73761cf0d26bc0064e09d6cc461003599b4e` through
[`bb032ef61663c7750846cff62c00527af5b264eb`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bb032ef61663c7750846cff62c00527af5b264eb),
tree `ffa8a34e1bd57b0a1dba331d6d4a71ceb723b5d5`,
`XuGap` subtree `ff618dd1bd5dbf5e1a8a587e04cdf208195649cf`.
All feed `PolynomialGap`. The 56 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3 and 8 and Appendices B.3 and C.1, especially TeX lines
741–744, 1203–1213, 1634–1702 and 1718–1720, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [CoordinateFrame](XuGap/CoordinateFrame.lean) | `5e02e7b6ac000661159a5202af4a04be7977229c` |
| [FrameMatrix](XuGap/FrameMatrix.lean) | `09ed837451fdbbae7493a7188b1e7a443c5dd46a` |
| [HarmonicGenerators](XuGap/HarmonicGenerators.lean) | `881959cc4b011c30c85754083b0cdd055c7dae66` |
| [InverseWick](XuGap/InverseWick.lean) | `72679dbf9429b27d99907417f9b975ed3cdca705` |
| [LongPlane](XuGap/LongPlane.lean) | `289b3309daf4a007325b3f242f2805383603fa07` |
| [LongPosition](XuGap/LongPosition.lean) | `c37ace1aefbdedb9d9932867db13f928b5d566f4` |
| [LongTurn](XuGap/LongTurn.lean) | `218d463033e700486629e7193d6f4b51e1eeda8e` |
| [ModePolynomial](XuGap/ModePolynomial.lean) | `2ccac5fdf8090d661401e8094b2aee78b555c320` |
| [ModeSamples](XuGap/ModeSamples.lean) | `f385717797437e3ad3f90f4de1d9fa0ca2d0121c` |
| [ModeSlope](XuGap/ModeSlope.lean) | `c80d76cfb1c16e80abf4fb8bb373224e7307535d` |
| [PlaneSpeed](XuGap/PlaneSpeed.lean) | `06b1cf73804b86311f439ee6d9ff2e7928941e42` |
| [PlaneTensor](XuGap/PlaneTensor.lean) | `71b662b6dbcc5407aaeac60ca9618bc0d858a031` |
| [PolynomialGap](XuGap/PolynomialGap.lean) | `520e829a0092dbcc67ea98e51be46098d4947bf5` |
| [PolynomialOrbitLift](XuGap/PolynomialOrbitLift.lean) | `f6c7b41ce96cd038bbf38c497f141a58bac27e98` |
| [PolynomialPath](XuGap/PolynomialPath.lean) | `365c864904cd81fea86c5b020430807a870b9049` |
| [PolynomialPullback](XuGap/PolynomialPullback.lean) | `df5a4503a6b4b5ada2994d79f89ac1a7ccc24a0e` |
| [PolynomialTurn](XuGap/PolynomialTurn.lean) | `6de60c9b6b484f718f76797172b75a7fbdfe4fca` |
| [RealOrbit](XuGap/RealOrbit.lean) | `913b0d7d6550895c6198c85325585950a9b27121` |
| [SpeedTurn](XuGap/SpeedTurn.lean) | `9f2537a446c5e43ad6d38e1a5cc69ce626db7ac0` |
| [TurnDerivative](XuGap/TurnDerivative.lean) | `d6d8a52890fe87d6ebfbb83dbf6a2c93a2e9e23a` |
| [WickMatrix](XuGap/WickMatrix.lean) | `1bb53dba997924233449d42ecc4c38dd446894ff` |
| [WickOrbit](XuGap/WickOrbit.lean) | `a4ed6975df4f5c5b9a7466d678e881879b1754e9` |

## Wick sign and duality

In the aligned 03 plane the momentum boost has both off-diagonal
entries $-\sinh t$. Pairing invariance and surjectivity of the momentum
map identify the actual position action with its inverse transpose.
Both entries become $+\sinh t$. With $W=\mathrm{diag}(-i,1,1,1)/2$,
the rotation with upper entry $\sin z$ and lower entry $-\sin z$
has both entries $-i\sin z$ after conjugation by $W$. At $z=it$ this
gives precisely the position boost. `RestAxes.orbit_boost` checks
the equality in the original frame.

`inverseWick` acts by $(W^{-1}MW)^T$, using the bilinear transpose.
This recovers $S^{-1}$ when $M=WSW^{-1}$ for a real isometry $S$.
The formula stays entire along the complex orbit because it only
divides by fixed nonzero numbers.

## Sampling and generators

A finite set of evaluation vectors spans the evaluation span.
Vanishing at these samples forces vanishing on the sphere and hence
in the mode space. A continuous linear left inverse decodes samples
of modes. Redundant polynomial coordinates cause no difficulty.
Real invariance puts the pullback back in this space. The invariant
inner product then gives the action on evaluation vectors. Finite
polynomial evaluation followed by decoding constructs the entire path.

The chain rule for real flows uses the supplied coordinate speeds.
The tensor square of $S$ is orthogonal on all 16 ordered pairs,
including the zero diagonal generators and opposite reversed pairs.
This gives both generator identities with a consistent indexing of
the sum of squares and its dual tests.

## Scope of the gap implication

`ModePolynomial.orbitLift` discharges the path data in
`MultipletChart.gap_from_polynomial_modes` for the specified angular
space. The hypotheses still require `AngleModes`, exact polynomial
restriction and stability under all real orthogonal maps. This last
condition on scalar tests is natural for full harmonic degree spaces.
It imposes no reflection symmetry on physical fields.

`WilsonAction.rotate` still requires coefficient covariance for every
group element, row, mode and pair of field labels. The parity and
Cartan laws are also inputs. The continuation concerns finite angular
maps. It supplies no continuation of correlators or remainder estimates.
The ordered expansion, angular translation, Ward and surface estimates,
chiral identity, tensor content, stress normalization and common sector
realization remain separate obligations.

Signed 2026-12-28 05:24 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
