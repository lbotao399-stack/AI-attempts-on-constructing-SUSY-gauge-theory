# Scope review of real tensor covariance and fixed-shape tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. No grading or H1
or U1 decision.**

I reviewed the 15 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `f14d93e2a93b0952649ca16f8bd92861d648ade6` via
`fd7374670f4999698df0e12416f38f4002f85ccb` through
[`fade87e96713692b2337451d2535607bbd9ba415`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fade87e96713692b2337451d2535607bbd9ba415),
tree `c3a7a096f0ee7ef17a2da8cb9889189a45f1556c`,
`XuGap` subtree `a26a168e4c3c0301a44478d83be6efac3c4b6249`.
All feed `RealAngularGap`. The 34 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices A.1, B.3 and C.1, especially TeX lines
1203–1213, 1257–1267, 1634–1702 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AnalyticRows](XuGap/AnalyticRows.lean) | `c2195da0370e55f193a08bcd69bd6d53e05416d9` |
| [ExponentCover](XuGap/ExponentCover.lean) | `c0d75522f42dcbebacc6f6678e8e9f99fd2d980c` |
| [FixedShape](XuGap/FixedShape.lean) | `47dd641dbbd59152a8fc260b3965fbd42e3bee5a` |
| [KernelCoordinates](XuGap/KernelCoordinates.lean) | `33c5013bb5139f69047f259a69851ae7b27105c0` |
| [KernelUniqueness](XuGap/KernelUniqueness.lean) | `f89f9f569792a98b6f9787e1c9af81e51c393722` |
| [OrbitPower](XuGap/OrbitPower.lean) | `998ce084b5b5afc67f24682509388ad607d10c16` |
| [PolynomialRows](XuGap/PolynomialRows.lean) | `47c44799d05668934e28be4c1df104e6e80b8afe` |
| [RadialBasis](XuGap/RadialBasis.lean) | `1cc6941179d6c8bc37cbe321183e0f93fda95848` |
| [RealAngularGap](XuGap/RealAngularGap.lean) | `46b5b6ca8e101951cc3386c5581b2f6c4d5c4e9a` |
| [RotatedRows](XuGap/RotatedRows.lean) | `dbe55d51e8133354d8d4fe5721c36c49e36ccffc` |
| [SlotVariation](XuGap/SlotVariation.lean) | `3a55af2488111767f782b20d562589e1394a2dc0` |
| [SpinTransport](XuGap/SpinTransport.lean) | `000a0f558f23ec36b51b7aa2fda8fe7382b35d61` |
| [TensorCircle](XuGap/TensorCircle.lean) | `7304267b0a37ef0f033a8ed938fae8dcf2b93e80` |
| [TensorCurve](XuGap/TensorCurve.lean) | `77357f5496fb07e5c9e24d44b7328c2ba986633e` |
| [UniformPowers](XuGap/UniformPowers.lean) | `e65070e4f55931e780a1574b39032a5285dcfa52` |

## Tensor coefficients

Conjugating the scalar expansion of a real monomial puts the evaluation
kernel in the linear slot. Complex coefficients then extend by finite
sums. The constant test and the reproducing identity recover every
angular input. Algebraic duals separate field-valued outputs even when
the output space has no topology.

`RadialBasis` expresses independence as germs at the collision.
Exact eventual covariance of the real sum therefore gives covariance
of each row. The tail may depend on the direction, rotation and slot
pair. Covariance only up to a decaying error would require a separate
argument. Scalar testing and the identity theorem continue the finite
tensor equality along the supplied entire curves. The constant mode
is fixed. Differentiating both ordered slots on the left Cartan circle
gives the two Leibniz terms with the common factor $i$ cancelled.

## Remainder powers

For continuous linear remainders on one Baire space the closed sets
using prefactor $n$, exponent $1/(n+1)$ and starting time $n$ cover
the space. Subtraction at an interior point gives a bound near zero.
Absorption yields one exponent and threshold on a bounded family.
A continuous compact orbit suffices. Choosing a lift of each direction
requires no continuity of the section. The application retains one
power of the radius for displaced terms. The actual angular error is
continuous on sufficiently small separated shells.

## Limits and advice

`MultipletChart.gap_from_real_covariance` retains `SpinTransport`,
including analyticity and the physical endpoints. A physical application
must realize these paths and the circle on the same spin tensors and
identify the real covariance of the truncated coefficient sum. The
analytic argument concerns finite tensors only.

`FixedShape` allows a new space and linear family for each error.
For section 8 identify the family with the actual fixed-direction
remainder on a Baire space of separated exterior tests. Prove the
bounded rotated family and its equality to the directional errors
on a common small-radius tail. Pointwise decay at each direction
alone does not supply these properties. Exterior probe coverage,
the Ward identities, tensor content, spacelike estimates, chiral
relation, stress normalization and locality remain inputs.

Signed 2026-12-28 06:08 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
