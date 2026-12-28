# Scope review of ordered Wilson coefficients and transverse boosts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 18 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `d2caa56c02b30905bdc49623797a8f9e40987aa8` through
[`e34c578c4a1548d4a70a44249b53be38af33f773`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e34c578c4a1548d4a70a44249b53be38af33f773),
tree `03c53ebe4012ad5edbafc5514030703c05338d04`,
`XuGap` subtree `bb9807d3f8399df0bb7552f7e5289539eee5a83a`.
The intermediate commits are `1d8781fe84f051269ee84dd3f06cb39e126bb2c1`
and `a79f3a2686d9b3b8926c52e27d22d114ed578ad2`. The final commit adds
the two axis axiom requests. All modules feed `OrbitalFixed`. The 49
distinct theorem names and axiom requests match the supplied direct Lean
logs. Only `propext`, `Classical.choice` and `Quot.sound` appeared.
Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4 and 5 and Appendix B.2–B.3, especially TeX lines 799–847,
889–920, 1608–1623 and 1634–1702, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AngularCoupling](XuGap/AngularCoupling.lean) | `d7e259a501a2f609f8b85aad12d18733efad9d4a` |
| [Bilateral](XuGap/Bilateral.lean) | `5e60df2dbaf1c82885ae9041b5f373a8f378f41c` |
| [CartesianTurn](XuGap/CartesianTurn.lean) | `4e2a16c78b21228cc504286a23b246b774930ffb` |
| [HarmonicPath](XuGap/HarmonicPath.lean) | `162ae948475e60fa1cb57436f25372eca7c69693` |
| [HarmonicTest](XuGap/HarmonicTest.lean) | `8fa7116ab7f7acfc206c868e24502ac0892b05a7` |
| [HarmonicTurn](XuGap/HarmonicTurn.lean) | `a34c701808b70791ee235f36f0e336516509b737` |
| [OrbitalFixed](XuGap/OrbitalFixed.lean) | `8b9cff216d454dff2fef4c0e2a91273aa5b82f10` |
| [OrbitalLift](XuGap/OrbitalLift.lean) | `0eafa104eedd143f225c206862151741cf555e10` |
| [OrderedCurl](XuGap/OrderedCurl.lean) | `8866beda89dfcb88eceeee8f2d4edd126ff645d1` |
| [OrderedOPE](XuGap/OrderedOPE.lean) | `1010d03c921a318ac8165057fe278e038a0db9e6` |
| [ProbeSeries](XuGap/ProbeSeries.lean) | `5f2ba0fa963ab54bbea9444b574dfc81a19765a7` |
| [ReturningBoost](XuGap/ReturningBoost.lean) | `a2677362da85a265cbc163f52983f3c640613b8c` |
| [TransverseBoost](XuGap/TransverseBoost.lean) | `f72e619820b6a6170d1ae981d2469e8a9746ca7d` |
| [TurnMoment](XuGap/TurnMoment.lean) | `bedd620e16d89078973669fc432e15f7f467752b` |
| [WeakPair](XuGap/WeakPair.lean) | `e98cfbc2f273a3f26ad066121e0553f02fc49de9` |
| [WilsonDrift](XuGap/WilsonDrift.lean) | `6071c8200d0f61c667d7a9d1c5309b066ce24c7a` |
| [WilsonMean](XuGap/WilsonMean.lean) | `bb4253bd427c7d3537f8c1a5b1f1bc294eeac10f` |
| [WilsonTable](XuGap/WilsonTable.lean) | `197bf3702bfa5f84268c9f9bf37152ee3b4ccc5d` |

## Ordered expansion

One finite table of bilinear coefficients suffices for the specified
ordered pairs. Testing the constant and directional modes gives
$(1,0)$ and $(0,f)$. The two contributions recombine exactly for the
local coefficient sum. The angular derivative carries $r/2$ with
$r=e^{-t}$ and an extra $-i$ in time. Factoring out $r$ leaves the
fixed test at $t=0$. The displacement therefore uses $r c_j(t)$ once,
with the ordered differences for the gradient and curl and the sum
of the two odd products. No coefficient limit or derivative of a
remainder is taken.

`OrderedOPE` requires a vanishing weak remainder for each indicated
Cartesian pair in each order **before** applying the displacement
factor. This holds by hypothesis for every fixed separated probe and
continuous angular test, with a common table over the spin parameters.
A bound $O(r^\delta)$ for an already weighted combination alone does
not imply this condition. Physical use needs the stronger component
expansions or a separate argument using weighted errors. Pointwise
spacelike operator control remains a separate requirement.

## Fixed transverse directions

The forward and reverse generator laws imply that the real rotation
action commutes with the finite Poisson inverse. Rotating the tested
velocities gives the shift identity. The return boost conjugates the
inverse forward boost by the aligning rotation. It scales the retained
and complementary spinors by $e^{t/2}$ and $e^{-t/2}$ respectively.
Momentum-position duality proves `RestAxes.return_fixed` for transverse
zero-time vectors independently of any harmonic lift.

Given `OrbitalLift`, the Cartesian identity at imaginary angles extends
to real angles by the identity theorem. The real rotations then fix
the evaluation vector, and a second application gives `OrbitalLift.fixed`
at the physical boost. Only finite-dimensional matrices continue.
Existence of the entire paths with the stipulated real actions and
imaginary-axis matches, coverage of the Wilson modes, and covariance
of the Wilson tensors needed for the weight-two primitive remain open.

Signed 2026-12-28 04:14 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
