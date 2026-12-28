# Scope review of the compact stress and axial current pairing

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed 26 additions in `n1/research/mass_gap_formal_20261227/XuGap`
from `4c3266867d1f46fa11fcc2471e936bab9b4b47ac` through
[`6d5f292407262aa4009a6f87e48ca0fd9917fb75`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6d5f292407262aa4009a6f87e48ca0fd9917fb75),
including `c15b606a9d6edf2ccca689e6c8055baace8e3359` and direct parent
`e90214a6eb01d817f5e548bb515574fdfc98df38`. Tree
`58974da6fb0e7d32a9c96275178a1e6022050c17`, `XuGap` subtree
`073e67d9038321e5744ef814a2893909a73035f1`. The two roots are
`StressContraction` and `PhysicalStress`. All 76 distinct theorem names
and axiom requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 7 and Appendices C, D.1 and E, especially TeX lines 1077–1106,
1711–1721, 1895–1919 and 2131–2179, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AxialRaising](XuGap/AxialRaising.lean) | `2682c86848b855a5a33b493e36160716210e0390` |
| [CartesianSlots](XuGap/CartesianSlots.lean) | `33e7482ce3d9132977ff00d6180268a849eaeff5` |
| [ChartDensity](XuGap/ChartDensity.lean) | `5d8db1812c4f84e6dbe7dfaabc999c2cc09d74f8` |
| [ChartLocalTest](XuGap/ChartLocalTest.lean) | `c39479000ebc0da8b79a663543b572384b413714` |
| [ChartPosition](XuGap/ChartPosition.lean) | `32854dfe2a9ed35ef356c0bd10ff1c2007ced1b6` |
| [CoreCutTest](XuGap/CoreCutTest.lean) | `7b40f18e7f419d97f48de2df44ad0a3c48b79887` |
| [CyclicPair](XuGap/CyclicPair.lean) | `f6cad497c8430f8025367ec9baf5d39257ae8fbe` |
| [DensityDerivative](XuGap/DensityDerivative.lean) | `4dc0e95632897c3b16d259c98a21f2cb550592b4` |
| [DensityLine](XuGap/DensityLine.lean) | `ea9ff3548d27b1d3a5adec16ae84fcdff244c310` |
| [DualDerivative](XuGap/DualDerivative.lean) | `c76ddc048e244b6974c5c34317d271c6b2c24569` |
| [HookContraction](XuGap/HookContraction.lean) | `eb5c217882001562ab466189db866a85bd3d2dc7` |
| [HookProjectPair](XuGap/HookProjectPair.lean) | `5df7dd86872d97c161d2e81397308e380217f99c` |
| [HookWeight](XuGap/HookWeight.lean) | `6013d529236b4f2fdf7c7e08a330bd425e0929ae` |
| [PauliExterior](XuGap/PauliExterior.lean) | `777579a904dcc5c7ad419691f259da9e7ca87483` |
| [PauliMetric](XuGap/PauliMetric.lean) | `8a2acd663333cbec4aa79b63a6015317f19a394a` |
| [PauliOrientation](XuGap/PauliOrientation.lean) | `3b719cc865703259ab8b5ba5f2724570e82beffe` |
| [PauliTranspose](XuGap/PauliTranspose.lean) | `c3038ffa947df7030973ac248e52ce2a854ad2dc` |
| [PhysicalLower](XuGap/PhysicalLower.lean) | `ef7cb7720b1963f597180adc2a32c2bbeea103ba` |
| [PhysicalStress](XuGap/PhysicalStress.lean) | `2681cbd74d8d285766f3e3aed61cfefdb9e615e2` |
| [RaisedDual](XuGap/RaisedDual.lean) | `ea7143fd5255ad6f534ea0f19de073c3dbc43265` |
| [RawStress](XuGap/RawStress.lean) | `3a8dffde65130faa5526595f81d08f8ec97289cf` |
| [StressContraction](XuGap/StressContraction.lean) | `f2b2c49cee9e036305e7ca90319cb48404c2fb1a` |
| [StressEntry](XuGap/StressEntry.lean) | `955d44797c8edee3a7534e165c5549e97456bd72` |
| [StressSum](XuGap/StressSum.lean) | `c70ab837714361ea17f11bdc7e58515406134cdc` |
| [ThreeKernel](XuGap/ThreeKernel.lean) | `e7e091dee7778a3bced02b260d6d8382f818d589` |
| [TracePair](XuGap/TracePair.lean) | `a208c1b91a8411bdcc30f655eb7fa7adb4a54375` |

## Same fields and common domain

On compact real tests `onHooks` is the sum of the two graded smears
from the given chart in the same sector. The common algebraic retraction
fixes these tests and their derivatives. No continuity or locality for
its extension to arbitrary smooth tests follows. Matching each indexed
projected tensor to its chart representative remains an explicit premise.

`position_read` identifies translated finite-band matrix entries with
the sector's point forms. Integration by parts along each axis uses
integrability of all three products. `core_from_bands` first holds a
finite-band input fixed while removing the output cutoff. Formal
adjoints then move both operators to a fixed test vector while the input
cuts exhaust the space. This proves the negative test derivative on the
whole smooth core without a boundedness or graph convergence assumption
on the smeared fields.

## Metric, phase and remaining inputs

The inverse Pauli reads send the spin metric to half the $+---$ metric.
The signed hook test retains antisymmetry, cyclic cancellation and
vanishing metric trace. These justify removing the projector inside
the sum. With $\epsilon_{0123}=1$, the raised dual has
$(*dJ)^{01}=-(dJ)_{23}$ and $(*dJ)^{23}=-(dJ)_{01}$.
`currentThree` is alternating and its distributional divergence gives
that raised curl. Changing $\lambda_*$ from $i$ to $-i$ flips both
the star and its coefficient. Relative to the fixed star the multiplier
is $-3/(4\kappa)$. The overall minus in `tensorWeight` cancels the
outer integration by parts on both terms.

`MultipletChart.stress_identity` supplies the identity clause of
`StressSystem` for every compact hook test. `PhysicalStress` transfers
point conservation to these tests and obtains ordinary spacelike
commutation from chart parity, even stress entries, current parity and
sector locality. Physical use still requires a common realization,
nonzero real $\kappa$, the supersymmetry stress normalization and the
stated matching, conservation and parity data. In particular the
ordinary large-radius charge law against each compact probe for the
same raised stress and raised momentum remains independent. These
lemmas alone give no sector gap.

Signed 2026-12-28 04:47 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
