# Scope review of the Cartesian angular construction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. No grading or H1
or U1 decision.**

I reviewed the 20 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `feb87181d312f6a76d7ed8d72ba93e9ad347766e` via
`22fa0f7aeea1b3e6dd84a6448e2b93d64036cace` through
[`666c38d2342b64f50e8cb1e26bf5c64681f67fad`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/666c38d2342b64f50e8cb1e26bf5c64681f67fad),
tree `181cf7aa78fa5bdb47d44134a5a210e0fa4f73fe`,
`XuGap` subtree `78be4dbd0d0bdec5555f83ce9e22ae1266d3b2e7`.
All feed `CartesianGap`. The 71 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices A.1, B.3 and C.1, especially TeX lines
1203–1213, 1257–1266, 1634–1702 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AngularCoefficients](XuGap/AngularCoefficients.lean) | `88a027721f68e9aeb09f6d4cc3708cdd035d39c2` |
| [AngularKernel](XuGap/AngularKernel.lean) | `bb2537d56166822aaa99ca1449ca87b1dbb1a7ab` |
| [AngularSupport](XuGap/AngularSupport.lean) | `32717bb0bda54e5a9f89d5bd8302062d3049d30c` |
| [CartesianComplete](XuGap/CartesianComplete.lean) | `7db3c92c58c38b5fb4357e8592893a06ec724539` |
| [CartesianGap](XuGap/CartesianGap.lean) | `51308577fd74d4d7d773075a546e5fe0df6ca6a1` |
| [CartesianGenerator](XuGap/CartesianGenerator.lean) | `71f7a098b05b0cdd5220424959ae2dc7972a2d1f` |
| [CartesianL2](XuGap/CartesianL2.lean) | `e447ed8739f78896ec7e4bab6442ed7e0364b8f6` |
| [CartesianModes](XuGap/CartesianModes.lean) | `e72de8ce58a58c29f621cc3ef5a0178a637dfc99` |
| [CartesianPull](XuGap/CartesianPull.lean) | `0aebe98dcedb38f70e22b9ce61cbe996eef99542` |
| [CartesianSlope](XuGap/CartesianSlope.lean) | `c8703742257f2523abcb64174244c551b0a35322` |
| [CartesianSpan](XuGap/CartesianSpan.lean) | `a042ece3d5930b779e6380f5cd5516322bb6e901` |
| [CartesianStable](XuGap/CartesianStable.lean) | `1d9481a0afffc232b51d264ea375d83325843ef1` |
| [CartesianTable](XuGap/CartesianTable.lean) | `0b02e3ad43b8919b526cefd906f9a8f6ebe4b2ca` |
| [CoordinateMove](XuGap/CoordinateMove.lean) | `352a2c754f2ee21fb2c927c3f1e52c19a6c221ce` |
| [CoordinateSpeed](XuGap/CoordinateSpeed.lean) | `2aedead397aeabca7dacc9fa17aeafa34af0fb2e` |
| [CoordinateTurn](XuGap/CoordinateTurn.lean) | `e646948272f9220fa80e2c6733e3e3c9bc3bbd1d` |
| [GivensSphere](XuGap/GivensSphere.lean) | `21de2ce211f4e1d3e5aa25c4938b9fa2f270b90d` |
| [GivensStep](XuGap/GivensStep.lean) | `350255b6210056af5a47027ae6fb90e0cb7f4e36` |
| [RadialDirection](XuGap/RadialDirection.lean) | `34ab0fef88dc5cb0d16d63b7dc23baf37b157b99` |
| [UniformAngle](XuGap/UniformAngle.lean) | `ca40c73db2a62ee0143959063e616441c800ea1b` |

## Probability and flows

Radial projection of normalized volume on the open unit ball gives
`uniformAngle`. The arbitrary value at zero affects a null set.
Orthogonal maps preserve the ball and commute with radial projection
away from zero. The preimage of each open neighborhood of a direction
contains a neighborhood of its half-radius point. This proves full support.

The ordered plane turns have velocity $w_j e_i-w_i e_j$. The diagonal
turns are identities. Three Givens rotations send each direction to the
positive time pole while retaining previous zeros. The argument covers
both entries being zero. This proves the generation property used for
the angular Poisson inverse. The sum of squares and the paired tests use
the same ordered indices throughout.

## Centered polynomials

The finite span of restricted coordinate monomials through degree $d$
is invariant under every orthogonal pullback. Its mean-zero subspace is
closed. Derivatives of rotated coordinates and products exist in the
uniform norm. Taking difference quotients in that closed subspace and
using the flow law gives the generator and its slope at every time.

Full support gives an injective map of these continuous functions
into $L^2$. The basis formula conjugates each value in the evaluation
vector, as required by the inner product convention. A linear section
of the monomial assembly map permits redundant coordinates, including
sphere relations. The resulting table has order at most $d$. Every
scalar polynomial in this span splits into a mean and a centered mode.

## Boundary of the composed statements

`gap_from_cartesian_moments` and `gap_from_cartesian_integrals` use the
constructed probability, flows and angular space. The physical table
is still input. In `cartesianModes_complete` the evaluation kernel
occupies the conjugate-linear slot. A conversion to a complex-linear
Wilson coefficient can use the conjugate expansion, or real monomials
and linear extension. The scalar decomposition alone establishes no
covariance law for field-valued coefficients.

The same-sector interpretation still requires the actual exterior
probes and Ward identities, finite tensor and rotation data, one
covariant expansion with controlled angular tests and matching
spacelike estimates, the chiral relation, stress and locality inputs.
Pointwise decay at each fixed shape alone supplies no control of the
angular integrals.

Signed 2026-12-28 05:57 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
