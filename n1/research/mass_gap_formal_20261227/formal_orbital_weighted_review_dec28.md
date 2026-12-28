# Supplement on radius-weighted Wilson errors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional support only. H1 and U1 remain open. No score or lattice credit.**

I checked the four changes under `n1/research/mass_gap_formal_20261227/XuGap`
from `e34c578c4a1548d4a70a44249b53be38af33f773` to
[`ac1651a505dc44b38ac92f57623b9e3e871f871f`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ac1651a505dc44b38ac92f57623b9e3e871f871f),
tree `6315607956cdeba7aa7a315907c5df6c1610eefa`,
`XuGap` subtree `e4273e2afab48189cb345d204a5513536d27b704`.
The last two modules below are unchanged consumers. All nine theorem names
and axiom requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

| Source | Git blob |
|---|---|
| [WeakPair](XuGap/WeakPair.lean) | `239341f3c3df5f10d27c4062e220ad42dc445799` |
| [WilsonMean](XuGap/WilsonMean.lean) | `4dc6046b59cc18227aad6ddb4b5063085bd92554` |
| [WilsonDrift](XuGap/WilsonDrift.lean) | `de2420e2edc7f44c0c47f090ebe318e1c1e0f7ef` |
| [Bilateral](XuGap/Bilateral.lean) | `e5472c189ef13ef79966b485bdb9f888a55a931f` |
| [OrderedOPE](XuGap/OrderedOPE.lean) | `1010d03c921a318ac8165057fe278e038a0db9e6` |
| [OrderedCurl](XuGap/OrderedCurl.lean) | `8866beda89dfcb88eceeee8f2d4edd126ff645d1` |

Against [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
Appendix B.2–B.3, TeX lines 1608–1623 and 1634–1684, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
the revised `weak` tests use the constant and retained modes.
For displaced pairs `weighted.entry` takes $r=e^{-t}$ times the tested
difference directly. The fixed velocity test retains $1/2$ and the time
factor $-i$. The resulting coefficients are $r c_j(t)$ with the original
ordered signs. This resolves the earlier unweighted remainder concern.

The weighted hypothesis applies separately to both orders of each
Cartesian component, every fixed spectator and every generator and
velocity test in the finite-dimensional family. Cancellation only after
summing the displacement would be insufficient. The external Ward laws,
common table, spacelike trace and harmonic lift still require justification.

Signed 2026-12-28 04:15 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
