# Scope review of the finite collision list and reference pole

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 0f4ef6a93880c2ee96af67829f524dd99ea33be7

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the thirteen additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `e6711ea979a555f0fcb2d438514df8ed799bf9f6` via
`d4c7c633b0772e35b0178896cdbaa4a37165c0d6` through
[`0f4ef6a93880c2ee96af67829f524dd99ea33be7`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0f4ef6a93880c2ee96af67829f524dd99ea33be7),
tree `d25a97b3d5584ae6310967d2700a44c2a6d58942`,
`XuGap` subtree `79b76ed6e0727350b2c2891b98742d60efd264c5`.
All feed `WindowPowers`. I matched the 49 distinct theorem names and
axiom requests to the direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–5 and 8 and Appendices A.1, B.2–B.3 and C.1, especially TeX
lines 799–815, 834–851, 889–938, 1203–1213, 1257–1267, 1607–1650,
1669–1698 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [CollisionPolarization](XuGap/CollisionPolarization.lean) | `86e3ec9bcae37a72c72b7109d4b38587ccb8034c` |
| [CollisionSpace](XuGap/CollisionSpace.lean) | `6fcf3b7b1a4be011cd72460b5bf01c6480e02ef4` |
| [CollisionWindow](XuGap/CollisionWindow.lean) | `2c4ad6a850b5327cc0d83ebf36e06ff418d6e867` |
| [ExteriorTurns](XuGap/ExteriorTurns.lean) | `eb514969ebd6d6c61aaaf251197d7dc51f26590c` |
| [OrbitFamilies](XuGap/OrbitFamilies.lean) | `d0aac9ec8d3a5302baf5a4ea4faba3b09d51e77f` |
| [OrbitLinear](XuGap/OrbitLinear.lean) | `1cbe3155b556737e7cc9e8a9ed8cbdddefef964b` |
| [PoleAction](XuGap/PoleAction.lean) | `11c2620042b83b99a3cc1619e50dba8126b9e852` |
| [PoleDirections](XuGap/PoleDirections.lean) | `6421ff2cbfc5e77cdfaa935502f9ade0a9ad6a2c` |
| [PoleFrame](XuGap/PoleFrame.lean) | `5b7e74d2d1caf5699910cf890b436e047319f193` |
| [PoleSpin](XuGap/PoleSpin.lean) | `c30341a061a0971b9845d1d45d88a4bd2b76057b` |
| [TensorOrbit](XuGap/TensorOrbit.lean) | `468c30697945142d23cfe128d4338e5852d0bd0e` |
| [WindowChoice](XuGap/WindowChoice.lean) | `f020332f3b4901bc02bdff9ce963e9cfc1c56814` |
| [WindowPowers](XuGap/WindowPowers.lean) | `74b3101a0bfafbef883b29836505346915202878` |

## The common window

The 46 labels consist of the scalar, eight barred descendants of the
axial current, sixteen mixed charge components, sixteen derivatives of
the current and five entries of the special tensor. Linear dependence
is allowed. The mixed term includes the derivative correction and
`velocity` includes the alternating primitive. Polarization works for
arbitrary spinors and displacements, including spatial directions.
`CollisionSpace.list` obtains all six families with both orders where
required, including the odd pair. The same span accommodates the spatial
one-form and primitive by their definitions.

Taking the finite union of tensor supports and keeping whole copies gives
one window whose restoration is the identity on the span. This proves
`TensorBasis.collision_window`. A particular window used downstream must
satisfy `A.contains Y s` together with the expansion and its estimates.

## Pullbacks and estimates

For a normalized spinor $u$ and $-\pi\le t\le0$, the pole turns to
$\cos(t)e_0-\sin(t)(\mathrm{spinRay}(u)-e_0)$. Choosing the negative
arccosine covers the sphere, including both poles. Determinant coordinates
in the adapted spin frame give continuous coefficients without a
continuous choice of lift in the original group. Finite tensor powers
and the diagonal phases give finite orbits, including the inverse action.
The tensor mask commutes with the action, so `TensorLaw.pole_restore`
recovers the actual inverse-rotated input. `EuclideanRows.compatible`
uses the forward action on the coefficients.

`ExteriorTurns` assumes the actual one-insertion pullback and the ordered
two-insertion pullback when both exterior radii exceed half the separation.
`ExteriorTurns.powers` transfers the assumed pole estimates to the orbit,
preserving the rate flag, input order and dependence of the bound,
positive exponent and threshold on the fixed angle, test and pair.
There is no new angular uniformity or uniform limit over shrinking bumps.

The combined implication still needs common test spaces accommodating
the continuous pullbacks of each separated probe, a single covariant
coefficient table on the chosen inputs, its pole and spacelike estimates,
and the physical realization of the tensor and Ward laws in one sector.

Signed 2026-12-28 08:28 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
