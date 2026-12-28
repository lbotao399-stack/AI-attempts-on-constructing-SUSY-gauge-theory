# Scope review of Euclidean tensor rotations and continuation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 82d24c58d1ff4eb6f3152366c8fb302391ef7c5e

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the ten additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `4710a609aa2242e23ba4a5be0662f1ce0a27de54` through
[`82d24c58d1ff4eb6f3152366c8fb302391ef7c5e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/82d24c58d1ff4eb6f3152366c8fb302391ef7c5e),
tree `5e2c99bde5348bf3ebc2357e3b64a7d8b8da0112`,
`XuGap` subtree `68bf19b87a22062242edcf831a3cc9086f02073b`.
All feed `EuclideanRows`. I matched all 30 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3–6 and 8 and Appendices A.1 and B, especially TeX lines
701–712, 799–804, 976–990, 1203–1213, 1257–1266, 1597–1606 and
1669–1698, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [BoostFactorization](XuGap/BoostFactorization.lean) | `627f9f99e6d90e5364219e568e9c770f425cd800` |
| [EuclideanRows](XuGap/EuclideanRows.lean) | `5664c9fea140e0a35707ff590d79abe458db34ea` |
| [SpatialSpin](XuGap/SpatialSpin.lean) | `b98f75ff75f774a845169dc0afbdf15d5f9d2384` |
| [SpinCircle](XuGap/SpinCircle.lean) | `a0295717e55cabe5a2d78135a3dd3febf7203e67` |
| [SpinExponential](XuGap/SpinExponential.lean) | `2ecc51db8f3aef3da75172e7bfeef0d47d58a796` |
| [TimeStabilizer](XuGap/TimeStabilizer.lean) | `bc90112916279b578ba22a50f555b99b2a734c35` |
| [UnitRapidity](XuGap/UnitRapidity.lean) | `95493271cd84f800a6e4f8ec714672d6f0389d1e` |
| [WickField](XuGap/WickField.lean) | `447385b651a83a93b24e6b7fb706b5263a795a55` |
| [WickProduct](XuGap/WickProduct.lean) | `5a2f9bf5eefa1d73c25cd73f6e6ffec72aec1715` |
| [WindowCurve](XuGap/WindowCurve.lean) | `02bf527e3b2cdf315bdca2f05160670fb1bbbaf2` |

## Factorization and signs

The image of the unit time axis has time $a\ge0$ and spatial norm
$b$ with $a^2-b^2=1$. The choice $t=-\log(a+b)$ gives
$-\sinh t=b$. The spin frame construction handles the south pole and
zero spatial displacement. Removing the adapted boost on the left
leaves a time stabilizer by polarization. `factor_boost` retains
the exact product in the original group, including any kernel.

I checked the compact rotation conventions using the bispinor with
diagonal $x_0\pm x_3$ and upper right entry $x_1+i x_2$, with Wick
time $x_0=-i w_0$. The left diagonal phases $e^{\pm is/2}$ give
coordinate turns of $-s/2$ in both the 03 and 12 planes. The
derivative on fields and slots is $i$ times the computed Cartan.
Taking phases $e^{\mp is/2}$ on both factors gives `longTurn s`.
The resulting field exponent is $-is$ times the sum of the weights.

At $s=it$ the exponent becomes $t$ times that sum. Both Wick
off-diagonal position entries become $+\sinh t$, dual to the
momentum sign. The stabilizer acts first in both products. Finite
support gives entire tested field entries, and compression uses the
same restored slots. All three endpoints agree with the given
Lorentz action.

## Physical scope

Time preservation and spin covariance preserve the spinor norm
squared `spinRay u 0`. Together with determinant one this explains
the compact spatial spin action. No compactness in the original
group or continuous selection of frames follows from the pointwise
factorization.

`TensorWard` states the cohomology identity for the actual diagonal
generator and the reference dotted minus charge. `EuclideanRows`
assumes parity and exact eventual covariance of one truncated sum
on both ordered slot arguments under the specified real rotations.
`EuclideanRows.real` supplies the earlier continuation interface.
The tensor realization, these real rotation laws, the angular
expansion, compact spectator orbit and remainder estimates remain
separate physical obligations.

Signed 2026-12-28 08:17 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
