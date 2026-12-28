# Scope review of finite Wilson slots and separated Euclidean probes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 22 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `3fe5698edcc21a8b19bc714eb21fa44a9ab57aed` via
`be7126d1e296ade50d51fda446136c50e2101c62` through
[`3d3302507e7b89a98b104ffb2625355cdc4d8532`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3d3302507e7b89a98b104ffb2625355cdc4d8532),
tree `73eb23b955579551211f2d59318d008207ad61fa`,
`XuGap` subtree `dfbfb531fc24c10aa3b70fcd8237fbee5deb6fd7`.
All feed `SeparatedGap`. The 39 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3, 4, 5 and 8 and Appendices B.2–B.3 and C.1, especially
TeX lines 741–750, 799–819, 833–867, 1203–1213, 1610–1623,
1634–1684 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AngularDrift](XuGap/AngularDrift.lean) | `e50ed6ec69ed6c8716d88e144a1f55369a2b1488` |
| [EuclideanSites](XuGap/EuclideanSites.lean) | `b237d5bef54e1a4218e6c9ae53e25d49c63e1b0c` |
| [FiniteSlotGap](XuGap/FiniteSlotGap.lean) | `2e9ccc302c6b93115e940c0a32dac72d20d864f6` |
| [FlowVelocity](XuGap/FlowVelocity.lean) | `e1b0735a6fa82a0a0f75ccbdf4cff8dc96b1ed15` |
| [FourProbes](XuGap/FourProbes.lean) | `28feee7c68438cba44402c775c41cd1ad9499ac8` |
| [OrbitMoment](XuGap/OrbitMoment.lean) | `1a2f9190e9f3b8a2333c9a0f90810bb16d625b3f` |
| [ProbeBracket](XuGap/ProbeBracket.lean) | `eb61789ed29cb1543fec89c71a4c57c3069fab85` |
| [ProbeSum](XuGap/ProbeSum.lean) | `f8d5ef48ecca1e912f1a9fa984f31e85d6c71e83` |
| [ProbeTranslation](XuGap/ProbeTranslation.lean) | `e14d61effc46f5d1a18f4a57a83ce4f470213337` |
| [SeparatedGap](XuGap/SeparatedGap.lean) | `9146d0c1c9ad66480357ba0b9d6b11bc90bca041` |
| [SeparatedRadius](XuGap/SeparatedRadius.lean) | `1b64f0b177ff4f0b84f5aec88af4b3b1a9367da7` |
| [SeparatedTests](XuGap/SeparatedTests.lean) | `822403579ad1cce4a8e4a6730eafee46456eb3b7` |
| [SeparatedVelocity](XuGap/SeparatedVelocity.lean) | `f8208c10694500aec54e3a6858e263633ac6ce55` |
| [SiteData](XuGap/SiteData.lean) | `ee1dc4bc5361aef49a40c57bff52401ea68b659c` |
| [SiteMotion](XuGap/SiteMotion.lean) | `811ecb1d95b8a41a7c2f7c63cbc547e1545d6d42` |
| [SiteSum](XuGap/SiteSum.lean) | `acea6e113dbac7e8ed4fd1f98a296b4b3be4aae4` |
| [SiteWard](XuGap/SiteWard.lean) | `3f0cff754102499279dbe7badccb87a2e6c80830` |
| [SlotAction](XuGap/SlotAction.lean) | `eed1ac1ec3168ea18bcc3286d0823026a0fb84ee` |
| [SlotCovariance](XuGap/SlotCovariance.lean) | `58d949335d38557f5b5639430061a3daec95e089` |
| [SlotTable](XuGap/SlotTable.lean) | `40ae97c489b8bd5350e9f02980494013c8278f94` |
| [TensorReadout](XuGap/TensorReadout.lean) | `0af7f556ca21a721b32374971f66e9f3b00706e2` |
| [TensorSlots](XuGap/TensorSlots.lean) | `f40a6721159c54d27d19de9f1ca95804824a367f` |

## Finite inputs

`SlotTable.extend` reads both arguments through the same linear
map from field labels to a finite coordinate space. The output still
belongs to the original field space. Expanding both arguments in
coordinate vectors proves `SlotAction.extend`, including the two
terms in the constant-mode left rotation. The result uses equivariance
of the readout on all labels. It needs neither injectivity nor
surjectivity. Covariance on the basis pairs for each row, mode and
group element remains input. The extended table also appears in
the physical estimates and the chiral relation.

## Separated sites

The sites $\pm e^{-t}\omega/2$ stay distinct. Each probe and each
finite collection of its variations and sums admit a common small
radius for all directions and field labels. The zero extension outside
that radius has no effect on the eventual identities. Oddness of both
charges and the parity involution cancel the two crossed terms in
`ProbeTransfer.bracket`. Taking half the sum of the two orders gives
the center derivative with Xu's rephased mixed anticommutator.
Spinor contraction then supplies the null derivative.

For angular motion the two partial derivatives enter with opposite
signs. The time component has the Wick factor $-i$ and all components
carry the half separation. Compactness bounds the continuous velocity
along the orbit at fixed radius, which justifies differentiation in the
integral. No estimate on derivatives of a Wilson remainder is used.

## Boundaries

`MultipletChart.gap_from_separated_tests` derives `ProbeWard` and
`AngularTranslation` from one-site and two-site Ward variations,
finite sums and actual site derivatives on the separated region.
Identifying the detecting probe family with physical point fields
still requires justification. The weak angular expansion, matching
spatial estimates, finite harmonic and tensor data, rotation identity,
chiral relation, stress and locality assumptions remain inputs.
A bound at each individual direction alone would require additional
control to pass under the angular integral.

Signed 2026-12-28 05:33 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
