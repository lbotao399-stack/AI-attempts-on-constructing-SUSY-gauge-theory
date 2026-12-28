# Scope review of collision rotation and physical segment frames

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 36 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `533e79da174ed3acae56c7e9292199cde4177dff` through
`b37927229d912981f8a2cfb4329bd271b95803ee` and
[`4fbfe3b45e8ac90c743308acb5f89c8754ffd202`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4fbfe3b45e8ac90c743308acb5f89c8754ffd202),
tree `78e5333fbb9f5f995adbb6bef5cf031a5268569b`,
`XuGap` subtree `6e76820a730c0f808ae0217ee5ce3366c34f5a0a`.
All 36 feed `OrientedBoost`. The 123 distinct theorems and axiom
requests match the existing direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–6 and 8 and Appendices B–C, especially TeX lines 799–848,
893–920, 976–1018, 1203–1211, 1598–1702 and 1786–1801, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Main source | Git blob |
|---|---|
| [AlignedBoost](XuGap/AlignedBoost.lean) | `5dacf36d544bcfa01ae6dce8626455b7e1b82692` |
| [CollisionSpin](XuGap/CollisionSpin.lean) | `1e32733a87c812c87095afb2fa1ae1910ed9ef90` |
| [DottedTypes](XuGap/DottedTypes.lean) | `2ac55680fa845ab9b3920a1ce16a8795c481d54f` |
| [FixedSeparation](XuGap/FixedSeparation.lean) | `427b7da87786f6f5a70265b706a41898806528e6` |
| [MeanWard](XuGap/MeanWard.lean) | `e2737a109b5879e413152a5de469bb4f66e5b148` |
| [MovingDeterminant](XuGap/MovingDeterminant.lean) | `e7ea3879a1ebc0e1661f4404ccad53ce6294d9e9` |
| [OrientedBoost](XuGap/OrientedBoost.lean) | `eba276495c7782f0eaac7d5b64f6c8d39c0930c0` |
| [OrientedMatch](XuGap/OrientedMatch.lean) | `1d06fa9ebe3a804954b53c4bbb4cd8f6d9e4bbab` |
| [PhysicalFrame](XuGap/PhysicalFrame.lean) | `4f9ab73b2010e1dce90561bff5c9b93d3de9217f` |
| [PointLorentz](XuGap/PointLorentz.lean) | `a83de5e156740034801dcd96e09e55b172107095` |
| [PointRotation](XuGap/PointRotation.lean) | `b07a52a69a2aa1e6b1555c68edced8dd7cf9a374` |
| [SpecialTensor](XuGap/SpecialTensor.lean) | `9a7b5f82a67b6b1f000848878285fed418613d96` |

## Rotation at collision

`ScalarRoot` fixes the reference dotted charge, physical unit and
nonzero squared mean in the scalar relation when paired with
`ScalarSource`. The separated identities pass through one finite
part. The actual null derivative kills the unit and commutes with
the complementary charge. Thus the difference of the contracted
mean and the derivative of the projected primitive is closed.
Its left Cartan eigenvalue is $1/2$, so `PointRotation.ward` gives
exactness by doubling the preimage. This is the local cohomology
input of section 8. The earlier shell argument is sufficient for it.

Boost selection yields an even primitive of weight two.
`CollisionSpin.matched` uses the same segment and reference primitive
in the angular and radial calculation on every positive cut.
It yields a match for one ray. A common gradient and Wilson order
across each entire transverse circle still need assembly.

## Physical frame and limits

The two normalized columns have determinant one. Their exterior
contraction preserves the sign of the fixed curl. `SpecialTensor`
anchors a covariant fourth dotted power to the original $B_*$.
The null Pauli pairing extends by real span to all displacements.
The spin lift $\operatorname{diag}(\sqrt E,1/\sqrt E)$ after rotation
expands $k_0+k_3$ by $1/E$ and keeps one fixed transverse reference
site. The reciprocal column factors cancel in the exceptional term.
The mixed term gains $1/2$ on top of $3/2$. This gives weights
$0,3/2,1/2,2$ for scalar, current, velocity and primitive in
`SpecialTensor.oriented`. Higher odd dotted powers give the required
extremal weights conditional on the representation copies.

The remaining work includes physical identification of the Euclidean
mean and angular tests, exact covariance of the truncated mean sums,
the shared spacelike coefficients and weighted Wilson regularity.
`PointLorentz`, `SpecialTensor`, dotted projections, `PointAxes` and
`CapLift` carry representation assumptions. A chosen spin lift fixes
its matrix. Compatibility on all other point fields must also hold if
the matrix map has a kernel. The common sector, locality, stress and
Ward assumptions still require the full section 8 composition.

Signed 2026-12-28 03:10 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
