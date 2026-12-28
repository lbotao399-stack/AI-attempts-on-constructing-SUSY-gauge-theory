# Scope review of short-distance expansions on physical rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 25 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `86555d8f643fff7532526aa3fe7fd19609f9e350` through
[`7e94522377dc80c15a41c4cc319258b14c113102`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7e94522377dc80c15a41c4cc319258b14c113102),
tree `bc4d1d54903e7134d84e1628b8bd1accdd6708a9`,
`XuGap` subtree `e3fb75e4e762c894b92d640a04f0e2ba786b812f`.
All feed `SpacelikeGap`. The 73 distinct theorems and axiom requests
match the supplied direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 5 and 8 and Appendices B.2–B.3 and C.1, especially TeX lines
890–920, 1203–1213, 1608–1702 and 1706–1759, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Main source | Git blob |
|---|---|
| [AnnularLine](XuGap/AnnularLine.lean) | `b56f4bf479d70533383311eee473542fe550db60` |
| [AnnularWords](XuGap/AnnularWords.lean) | `198116501e672d42ac9a4e213f5f1204a1f02881` |
| [DampLift](XuGap/DampLift.lean) | `b5327b4bd67bb4884797ba1cab29de323010912e` |
| [GradientBasis](XuGap/GradientBasis.lean) | `597d3ddc5ea5928e1ff735227eca38d4d6a16f88` |
| [KernelLimit](XuGap/KernelLimit.lean) | `28acacfd7cce6278ec937c2bb8e4f903765e5f36` |
| [LiftRay](XuGap/LiftRay.lean) | `9dc28fc987a3f0caf37c5c1e1eff3fd9ae5af9af` |
| [RecoveredWord](XuGap/RecoveredWord.lean) | `4eeb73dcf35cc4555db58c3821bc7c6e250517fb` |
| [ShortExpansion](XuGap/ShortExpansion.lean) | `00159ae2c667e72b8917fd839d4f505764254288` |
| [SpacelikeGap](XuGap/SpacelikeGap.lean) | `542b2edc641c1483d87a53fb5616d7b388bf2d66` |
| [SpacelikeInputs](XuGap/SpacelikeInputs.lean) | `9a05446dbbc80bcd24f301f16fc72f225cd85e67` |
| [SpacelikeTrace](XuGap/SpacelikeTrace.lean) | `7bbc64b2f286fa317ef928592234d2d3965b89bd` |
| [WeightedRay](XuGap/WeightedRay.lean) | `245bffa8126c61176bee7d1c83c7e89a86bee349` |

## Radial integrals and spinors

`ShortExpansion` supplies locally integrable scalar coefficients and
one weighted remainder of order $O(e^{-\delta t})$ for $t=-\log r$.
On each fixed ray the expansion must eventually hold simultaneously
on all positive energy cuts. Cut-dependent thresholds would leave a gap.

Finite-separation regularity comes from the chart's separated products.
For $0\le t\le T$ the sites $\pm e^{-t}x$ with $x\ne0$ retain a common
positive margin. This gives coherent cuts with uniform polynomial bounds
on that interval. Cut continuity comes from the separated motion.
The ordered uncentered displacement words retain the factor $r$.

For growth degree $m$ the two-sided damping of order $m+2$ makes
successive cut differences summable in operator norm. The limit restores
every positive cut. Choosing $m$ large enough for the compact interval
and twice the expansion order gives a single weight on the whole ray.
The countable continuous approximants give strong measurability almost
everywhere. Local Bochner integrability follows by domination. Eventually
the recovered residue equals the further damped input remainder, preserving
its decay. This establishes `WilsonAlong` without assuming measurability
of the original operator remainder.

Bilinearity of the physical pair and linearity of the one-form give
`logN_sum`. Raising both basis expansions to the larger order and taking
their linear combination produces one physical gradient family for each
spatial direction before choosing the transverse spinor.

## Scope of the implication

The two basis inputs for $N$ and the transverse input for $M$ suffice
for the radial integrals. `AngularSheet.trace` additionally requires a
weighted expansion of the physical $U$ with the specified mean and
angular coefficients. `AngularColumn` supplies a common Euclidean word
across directions and eventual linearity of its tests. These angular
data, the mean and stabilizer identities, and the earlier chiral,
representation, locality, Ward and stress inputs still need justification
on the same sector.

`MultipletChart.gap_of_spacelike_expansion` then gives one $e>0$ with
$HP_e=0$, the vacuum-line cut and invariant mass squared at least $e^2$
on nonzero joint support. The reduction to Xu's stated continuum inputs
and their realization in the target theory remain open under rubric 2.0.

Signed 2026-12-28 03:47 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
