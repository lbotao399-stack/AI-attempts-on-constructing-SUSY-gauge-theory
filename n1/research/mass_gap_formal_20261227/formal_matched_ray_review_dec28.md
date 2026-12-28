# Scope review of physical unit matching and the primary circle

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed all 17 additions under `XuGap` from
`d9af85f12ababc0faf2c95f6c45c7f2d91982858` to
[`5aef63a5f42ec42a6080ca3829ac0a0df772b070`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5aef63a5f42ec42a6080ca3829ac0a0df772b070),
tree `7d096a723bba97259f5f4811590761c1b397d809`,
`XuGap` subtree `201c8395bef1530e2684f885074252bfe11e442a`.
All 17 feed `CircleInputs`. I matched every theorem and `#print axioms`
request to the existing direct Lean logs, with 43 distinct reports.
Only `propext`, `Classical.choice` and `Quot.sound` appeared.
Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–5 and 8 and Appendices B–C, especially TeX lines 800–956,
1193–1218 and 1539–1745, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [CircleInputs](XuGap/CircleInputs.lean) | `8cae7074d2e0d91c7a14a33c38acd38440f8dcd4` |
| [CommonPrimitive](XuGap/CommonPrimitive.lean) | `a7d1a5c726ce3e440bb1a87b9ab63a40eb28ce5b` |
| [DottedProducts](XuGap/DottedProducts.lean) | `803aa91d1b465575e4daf8e68fcc73bf55a2ebf9` |
| [InnerRadius](XuGap/InnerRadius.lean) | `55bc6b37aa01f6440ef2554c445e050fa5456eac` |
| [MatchedCut](XuGap/MatchedCut.lean) | `626bfd4d2904c17f852bb0935c51612613ca4415` |
| [MatchedRay](XuGap/MatchedRay.lean) | `72314d2a31f9a816c682193b4e696771a2d6ee6c` |
| [PhysicalInitial](XuGap/PhysicalInitial.lean) | `69fe152e4ec8b41121217e3dd745be5a68592fa9` |
| [RayInputs](XuGap/RayInputs.lean) | `f0ccc12d5b847a26ee1cd93ac1aa2a3d6ce19b5c` |
| [RayRemainder](XuGap/RayRemainder.lean) | `43c9fe3889e52dc9314a6f8acbb1993f3cfc95cf` |
| [RotationSlot](XuGap/RotationSlot.lean) | `85acfa45f13b0ad13097aebd42e2a454aeae2996` |
| [SegmentField](XuGap/SegmentField.lean) | `dfa9634438ee3cc78ec26d17355878fbf19def6e` |
| [SegmentIntegral](XuGap/SegmentIntegral.lean) | `1edf40d6c5a952dfa262bc74b8634f7e8c9a0c0f` |
| [SegmentPrimitive](XuGap/SegmentPrimitive.lean) | `4d4bea525f67caf06d5f968169dec7fab6c2dc88` |

## What the implication proves

For $t\ge0$, $r=e^{-t}$ keeps the sites distinct and inside a fixed
segment. `LocalLine.interval` uses the polynomial point bound to get
a constant bound for $0<E\le1$, keeps both odd products in order, multiplies by $r$
and enlarges both variation approximations to radius $1+\|x\|$.
Their costs may grow toward collision. In the rotated frame the
corresponding radius is $1+\|y\|$. The bounded kernel approximation
and restoration argument gives the two inner limits there. The
one-point transformation laws and fixed reference fields give weight
two for the integrated term and its sum with the local primitive.

`sharedRay` makes the difference between the uncentered physical pair
sum and the Euclidean mean plus angular local sum tend to zero in norm
on each positive cut. `shared_bound` suffices given a common weighted
remainder tending to zero. `WilsonAlong` restores the radial integrands
on every positive cut. Integrating from $-t$ to zero gives both terms
with positive sign. The common finite part acts after integration.
The argument needs no derivative estimate on the Wilson remainder.

`RotationSlot` identifies the charge and the two translation components
used in `local_action`. `unit_operator` obtains an equality of compressed
operators for every positive cut before any transfer test. The gradient
combines the fundamental dotted component, the angular primitive and the
restored radial integral. `CircleInputs` fixes one such linear map, its
energy power and the finite part before choosing the perpendicular ray.
For the higher dotted terms, the proof spans the $1\times(2k+4)$
component space by extremal evaluations on an open set and maps it
into the span of physical odd fields. With `CapLift` the
result is `RootedGradient` for the primary current at the chosen $w$.

## What H1 must still justify

The abstract direction `K.w` connects to the physical line through
`sharedRay`. The scalar mean, unit and constant in `CollisionDescent`
can vary by ray subject to a common `S.q K.v`. Identifying these with
the physical scalar product, identity and $\xi=v^2\ne0$ needs a common
realization. The actual descent for both scalar and fluctuation, the
complementary spin frame, the low powers and the reflected estimate
also remain to be supplied.

Section 8 permits rotation exactness on local cohomology directly.
The `RotationShell` route here additionally requires its shell Ward
laws and a Wilson truncation for every shell and point pair in its
spaces. The special curl, angular test identities, stabilizer and
adjoint intertwining, point covariance and extremal dotted-component
laws are inputs. Casimir eigenvalues alone do not give those laws.
The weighted radial kernels in both frames require local Bochner
integrability and almost everywhere strong measurability in operator norm. The B.3
decay estimate alone leaves that regularity to prove.

Signed 2026-12-28 01:08 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
