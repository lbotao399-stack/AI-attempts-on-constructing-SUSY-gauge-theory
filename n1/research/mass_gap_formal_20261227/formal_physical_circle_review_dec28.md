# Scope review of physical pairs and the common gradient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 32 additions under `XuGap` from
`6fef11dd0e49e5ac5d8ad33dc7871ac729aa1b40` through
`e1eddaf2f6fc4de3a2f7111e6501a620beba04f2` and
[`c2c12477704320839c0f7dd40eb19747abd5b601`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c2c12477704320839c0f7dd40eb19747abd5b601),
tree `441cce2acf6574f861fe3359b234f3b708cceeca`,
`XuGap` subtree `4ffc7cc2fbb42e0f47463acdd1014d0137e98643`.
All 32 lie in the import chain of `PhysicalCircle`. I matched the
86 distinct theorem names and axiom requests to the existing direct
Lean logs. Only `propext`, `Classical.choice` and `Quot.sound` appeared.
Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 5 and Appendices B–C, especially TeX lines 888–956, 1539–1804
and 1849–1890, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ChartTurnPair](XuGap/ChartTurnPair.lean) | `0151c8ad9326e362f10bc6779ffb8014ed3c7a13` |
| [FixedPrimitive](XuGap/FixedPrimitive.lean) | `6898d7b1480420c7b2d9a499a9c6129caf22597a` |
| [HighSpan](XuGap/HighSpan.lean) | `e55462b75dcdc909585b2dc6567e3fccdc6eec23` |
| [KernelLocal](XuGap/KernelLocal.lean) | `943b45582678247495dee13de9fe830f073f3f73` |
| [LineFrame](XuGap/LineFrame.lean) | `2f023c8bff062b6e426c26e883040c86041c4cbf` |
| [PhysicalCircle](XuGap/PhysicalCircle.lean) | `692163a9f2e2844c90c98ee6f37b03771af8b3bc` |
| [PhysicalMatch](XuGap/PhysicalMatch.lean) | `82701ccbc11ade317094050db5c71bc3cd896d2e` |
| [TurnPair](XuGap/TurnPair.lean) | `c393d309367aa8718935b4595470d82f1f0500a4` |
| [WilsonClosure](XuGap/WilsonClosure.lean) | `e1e2207385a2c3b64b31464a1d00ef5471599bb1` |
| [WilsonTurn](XuGap/WilsonTurn.lean) | `286586c498875b294b40d155a67d4a57c5cc96f7` |

## Covariance and locality

`PointTurn.pair` derives the law for the actual ordered separated pair
from two one-point laws with nonzero factors. The sites must map to
distinct spatial sites. The inverse boost enlarges the external energy
cuts. Pulling short time shifts back into the original separated regions
permits graded locality before conjugation. The tilted product limit then
identifies the target pair on finite-energy legs, retaining the full
intermediate sum. The time window can depend on the fixed boost.
`LineFrame` uses one frame and fixed reference fields. Component weights
$0,3/2,1/2,2$ give weight two for all four terms of $M$, including both
orders of the odd pair. Low powers and parity in each frame remain inputs.

`WilsonWord.integrated_closure` tests the common finite part in the
quotient by a norm-closed subspace. This avoids assuming continuity of
the finite-part functional. Bounded kernel approximants give polynomial
growth after restoring the two energy weights. The inner approximations
of the separated terms need a common localization radius. Their costs
may depend on separation. `WilsonWord.turn` uses continuous matrix
entries in each frame. Applying these results still requires actual
weighted expansions, local Bochner integrability, control of the
remainder and local approximations for both inner variations.

## Unit terms and composition

`FixedPrimitive` assumes coherence, weight two and local limits of the
reference variations. It gives $O(E^3\sqrt{s})$ before the normalized
dotted charge contributes $\sqrt E$. For the finite span of odd fields
of weights at least $3/2$ with local reference approximations, the null
derivative gives $O(E^{7/2}s^{5/2})$. Individual frames may differ.
`PhysicalMatch.error` combines these terms with the radial integral
and subtracts the far endpoint, giving $O(E^{7/2}\sqrt{s})$ on bounded
positive ratios and the strict timelike vacuum estimate at fixed $s$.

`PhysicalMatch.unit` assumes the unfiltered identity on every positive
cut. `PhysicalCircle.rooted` fixes the sites $\pm w/2$, centering and
one linear $K$ before the normalized perpendicular ray and transfer test.
The centered radial primitive adds to that same $K$. The complementary
charge, frame and two unit terms may depend on the ray.

The collision identity, physical primitive data, `MovingSite`,
`CapLift` and the common sector still need realization. The primary
`RootedGradient` feeds `curl_estimate` given all unit spatial directions,
the transfer support condition and $v\ne0$. At this pin `kinematic_gap`
still takes `CircleData` for both hands. Composition needs a bridge and
the reflected estimate.

Signed 2026-12-28 00:57 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
