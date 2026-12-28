# Scope review of the chiral product and physical spatial slice

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 31 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `10989f5aa480cd1a56b9dc683ba25bf3028dba28` through
[`7dfb0afee5bc19006af385cec799cd8eeb673dbd`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7dfb0afee5bc19006af385cec799cd8eeb673dbd),
tree `9b8beb6d1e741d9eada6e9356931f1adccc4c164`,
`XuGap` subtree `453219cd0b96a0665acf90edeebd361fe55e82eb`.
All 31 feed `ChiralGap`. The 108 distinct theorems and axiom requests
match the existing direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4, 5 and 8 and Appendix B, especially TeX lines 833–847,
890–919, 1203–1213, 1598–1605 and 1634–1702, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Main source | Git blob |
|---|---|
| [AngularRay](XuGap/AngularRay.lean) | `47d8d6a146bcbea02c8dd233834be27f52975f96` |
| [ChiralGap](XuGap/ChiralGap.lean) | `3c3b5c866683fe905133a3cd25161d08dd1484ce` |
| [ChiralProduct](XuGap/ChiralProduct.lean) | `6557c45f48bb7be3dd55cc1ca52c761d044f7572` |
| [DottedContent](XuGap/DottedContent.lean) | `7ba42fd077380727919c156354eee95d380d9b1a` |
| [EuclideanInputs](XuGap/EuclideanInputs.lean) | `07937083889fab4a2a1f1db097ca8e6d33360741` |
| [HalfComponents](XuGap/HalfComponents.lean) | `0075cf47d87eb2cc273dbf75e2cc71a332e67559` |
| [LeftCasimir](XuGap/LeftCasimir.lean) | `11c5b6a446ce5927e49ea14a01d4b756f7ffb597` |
| [LocalWeights](XuGap/LocalWeights.lean) | `a57f831e6a8b4d8932f59f70c2be8e902a0a13ad` |
| [MeanInsertion](XuGap/MeanInsertion.lean) | `37b5e3fac076c71e0ac19e23133faed4b65f91d8` |
| [SphereGradient](XuGap/SphereGradient.lean) | `ad502a9749453a98c05dd8fb8783b527c5c3ca91` |
| [TensorDottedFrame](XuGap/TensorDottedFrame.lean) | `43892143076038f65263d7a2b06d096f5bad50e6` |
| [TensorProjection](XuGap/TensorProjection.lean) | `c1f4b9d26284a8140eb6d07d0e9e2dfd90b60280` |

## Projection and assembly

The reference identity uses one arbitrary primitive $Y$, one unit
and the actual nonzero squared mean. Finite eigenvector decompositions
give unique linear projections. On left scalars the reference dotted
charge satisfies $qP_{\mathrm{odd},1/2}=P_{\mathrm{even},0}q$.
The target projection fixes the scalar relation.
The degree-$n$ dotted basis has weights $n/2-i$. Exactly $n=2i+1$
survives. Degree one gives one linear column. The higher odd degrees
supply the required spin copies. Transport uses the same physical
rotation and inverse boost as the segment comparison.

`MeanInsertion` includes the factor two at the scalar. Its covariance
gives the contracted mean weights. `EuclideanInputs.oriented` places
the sites at $\pm w/2$ on the zero-time slice and chooses one
`GradientOPE` and radial order before the transverse spinor. The
rotated sites still qualify for `RadialInputs`. This closes the
circle-wide assembly under the stated premises. The resulting
`MultipletChart.gap_of_chiral_product` gives $HP_e=0$ for some
$e>0$, the vacuum-line cut and the invariant mass bound on the full
joint support away from zero.

## Premises to justify for H1

`Weights` covers every lift of each specified matrix, forcing the
matrix kernel to act trivially on point labels. `PointParity.label`
includes zero components. The Casimir and dotted coordinates require
finite tensor decompositions per field. `MeanInsertion` requires
eventual exact equivariance on all of $V$, beyond a remainder tending
to zero for the specified words. I found no internal contradiction
in these conditions.

The sphere type fixes the spatial evaluation. Identifying its
probability measure, modes and tests with the spherical mean of the
physical product remains open. The separated and angular Ward data,
stabilizer, shared expansions and weighted Wilson regularity still
need justification alongside the spin, locality, stress and Ward
hypotheses on the same sector.

Signed 2026-12-28 03:31 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
