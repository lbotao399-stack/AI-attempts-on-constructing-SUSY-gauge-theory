# Scope review of the oriented special curl and the sector implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 14 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `578a5ffcdc8936ed81325b0f95f01542f8efa508` through
[`bbfee757e83c31600b3e06c70f1bf38f3e6a97f3`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbfee757e83c31600b3e06c70f1bf38f3e6a97f3),
tree `9bc70fb31827ae1d446efd0223be7235fab11b37`,
`XuGap` subtree `0570fd643c3c2ed929fd6b43c4d3dce7e73d4ac0`.
All 14 feed `SpecialGap`. I matched all 46 distinct theorems and
axiom requests to the existing direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–6 and 8 and Appendices A and B, especially TeX lines
785–848, 860–916, 1009–1039, 1203–1211, 1424–1446 and 1608–1620,
SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AlignedSpin](XuGap/AlignedSpin.lean) | `e9c014fa8bffb87859c2aeb225a66a1ed4e49e1b` |
| [AxialSlots](XuGap/AxialSlots.lean) | `1819ed1465512556d623684bce0e9c8e0c9311c3` |
| [DottedDerivative](XuGap/DottedDerivative.lean) | `0fdb702cc59da0314644f5ce57295517569a1e8f` |
| [DottedDeterminant](XuGap/DottedDeterminant.lean) | `3776ad6b8bbbcd254a20c8e27800aa9ed95af2bd` |
| [DottedMotion](XuGap/DottedMotion.lean) | `06ddd9bd0abc3fed819a64cbe7787f3ba78d397c` |
| [DottedSlot](XuGap/DottedSlot.lean) | `1d3f3c6180f60f83cefde828499575de02112850` |
| [OrientedGap](XuGap/OrientedGap.lean) | `e99e76712720bdcfc7c7ebe0c5b146ba156ce8f3` |
| [OrientedSite](XuGap/OrientedSite.lean) | `129101ebb798ae7088d3400c4579b83b07b45018` |
| [PhysicalDescent](XuGap/PhysicalDescent.lean) | `118c66bf3feacbedeb75f37284fb60c0e3f24d13` |
| [PrimitiveTypes](XuGap/PrimitiveTypes.lean) | `d8ad566026a34ee4c589f2c314e0fe98a8c3bf8e` |
| [SpecialGap](XuGap/SpecialGap.lean) | `e786e783eb92adfdd945fb4f79c41e27c7cea149` |
| [SpecialInputs](XuGap/SpecialInputs.lean) | `f3b8ad43d0edeee93bd5a3e75a228c8cf397dccc` |
| [SpecialSlot](XuGap/SpecialSlot.lean) | `159c4cc8537608bbfb81a2729625f2ed8c1fbfb4` |
| [VelocityCurl](XuGap/VelocityCurl.lean) | `0e04e8c7aa88cb8c98c2818ba72ff53db2de904e` |

## Orientation and descent

For normalized $u$, the retained column $d=\bar u$ and the
complement $z=(-u_1,u_0)$ have determinant one. The complementary
charge acts second, so $q_z q_d=\det(d,z)\bar Q_1\bar Q_0$ in
zero-based indices with the phase already included. Detection on
both parities of the real smears gives the first descent with
$c_1=-1/(2c_X)$ and $a_{iz}=Q_i S/2+c_1 q_z J_{id}$.

With the displacement slot first, the mixed primitive is
$Q_i a_{kd}/2-c_1\partial_{kd}J_{id}$. The retained entry has
$\partial_{1d}a_{0d}-\partial_{0d}a_{1d}=q_z B_*$, consistent
with the paper's raising convention. Resolving any column $y$ as
$\det(y,z)d+\det(d,y)z$ and contracting with $u$ and the inverse
Pauli coefficients gives $\partial_x a_n-\partial_n a_x=q_z b_{xn}$.
The positive velocity is $x=w/2$. This is precisely the contraction
used by `MovingSite`. Its primitive parity comes from the segment data.

## Vector slots and conditional scope

The aligned normalized spinor supplies two real half-weight factors
through axial covariance. Undoing the chart normalization fixes a
single comparison field for all boost energies. The four table basis
vectors recover all $J_{ij}$. Choosing a transverse spatial direction
for each ray supplies the frames. The mixed term then belongs to
`curlSpace` by variation and translation of these vector components.
The exceptional term uses the separate `evenTypes 2` premise. The
previous power estimates apply to their sum.

`gap_of_special` fixes the chart, scalar, angular and dotted data and
finite part. A unit spatial direction determines a gradient and Wilson
order before polarization. For every transverse normalized spinor the
constructed primitive enters the matching on the physical cuts.
The implication gives some $e>0$ with $HP_e=0$, vacuum-line cut and
mass squared at least $e^2$ everywhere else on the joint support.

H1 still needs a common physical realization. The fixed-frame
`PointMultiplet.curl` alone does not construct the oriented spin-two
family or its boost laws. `SegmentTurn`, alignment and the ray's
rotation, dotted, angular and Wilson hypotheses remain inputs.
`RotationSlot` identifies the charge and retained derivatives. The
other flux fields and the rescaled special primitive must still be
matched. The two segment frames can be chosen separately. The
assumption `hξ` gives a nonzero squared mean. Identifying the collision
data `ξ`, `one` and `Φ` with that square, the physical identity and
the angular mean of the two physical $S$ insertions remains open.
The spin, locality, stress and Ward assumptions of the earlier sector
implication also remain.

Signed 2026-12-28 01:49 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
