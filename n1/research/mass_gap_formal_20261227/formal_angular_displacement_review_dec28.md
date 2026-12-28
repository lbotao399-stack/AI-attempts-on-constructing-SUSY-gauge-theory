# Scope review of the Euclidean angular displacement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 17 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `db37845f7b81ad27eaf4da27b84ba74893e83576` through
[`31bb31f3dfe408231f544cb0b75358857152e3a9`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/31bb31f3dfe408231f544cb0b75358857152e3a9),
tree `23768f9badd1fc07aa625cb36e07b16cffd554ff`,
`XuGap` subtree `8ba3b116a0db612f09b5c3f2451d60e4adfd3f44`.
All feed `AngleMatch`. The 47 distinct theorem names and axiom requests
match the supplied direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4, 5 and 8 and Appendices B.2–B.3 and C.1, especially TeX lines
799–847, 889–920, 1203–1213, 1608–1623, 1634–1702 and 1718–1721, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AngleMatch](XuGap/AngleMatch.lean) | `0ee44416bbec488e295d9f52ac8abe4a92c7f9ad` |
| [AngleModes](XuGap/AngleModes.lean) | `c8a965274aa7176fa4ff36dbe33d8ed055c12cf0` |
| [AngularTranslation](XuGap/AngularTranslation.lean) | `41c58b3b148b6c5cdaeb391f6fc9ccf9dc10c933` |
| [DisplacementTests](XuGap/DisplacementTests.lean) | `43835a78c5495ce58c7fe5bad78f628f9ceb2fe4` |
| [GreenAverage](XuGap/GreenAverage.lean) | `058cd3329016be1eebe66823c8d7fd8e331e715a` |
| [ModeLaplacian](XuGap/ModeLaplacian.lean) | `47b4d5dc746df0591525ee16fde1b9bdb2326c86` |
| [ModeSymmetry](XuGap/ModeSymmetry.lean) | `27ea2871c4b92064a52371fdfbd9fa767340bd93` |
| [PairValue](XuGap/PairValue.lean) | `da6c5fb9dfdf04ec1e3bcfa1c37135ef9c431987` |
| [PairVariation](XuGap/PairVariation.lean) | `b5b3fcc7081f6cb485b11066919d3c5b32c52198` |
| [ProbeDisplacement](XuGap/ProbeDisplacement.lean) | `e8959622c9ed3a19f901ceab395b480b91cd24a3` |
| [ProbeMean](XuGap/ProbeMean.lean) | `84439a332f5650c446bd211ee5d9d1ec0f06bdef` |
| [ProbeWard](XuGap/ProbeWard.lean) | `1ac47785614101d29e6a9c7ac62b1caad2043bf5` |
| [SphereFlows](XuGap/SphereFlows.lean) | `5c3e283981e8098e325fd56eedb4d84abf605ff8` |
| [SphereLaw](XuGap/SphereLaw.lean) | `6835a8ab535bc2e121884025b63a226a5765a1ed` |
| [SphereMoment](XuGap/SphereMoment.lean) | `0965f4ff51ac2296f30a3aefa45cd0d89f0fa0ff` |
| [TestExpansion](XuGap/TestExpansion.lean) | `625e787a69138fe427fe1d4d0a2be454bb135396` |
| [VectorSlot](XuGap/VectorSlot.lean) | `f213933852eeff983418a66e91d12638cab868f6` |

## Signs and scope

For the two sites at $\pm r\omega/2$, the relative derivative subtracts
the action in the second slot. Center translation adds the two actions.
With $D$ the displacement derivative and $P$ the null derivative,
$qS=0$, $qa=PS$, $qd=DS$ and $Da=Pd+qb$ give the gradient
$dS-Sd$ and the even primitive $bS-Sb+da+ad$ in site order.
The grading supplies the minus signs when $q$ crosses the first odd
factor. The common time multiplier $-i$ converts $i[H,\cdot]$ to
$[H,\cdot]$ for the chosen Euclidean continuation. Each velocity carries
$r/2$. `ProbeWard.first` also gives the center derivative of the scalar
mean with both insertions counted.

Rotation invariance gives the integration by parts sign. The generators
$D_i$ are skew on the supplied zero-mean mode space. The hypothesis that
common invariants are constant makes $B=-\sum_iD_i^2$ injective, hence
invertible in finite dimension. Testing the displacement by
$D_i B^{-1}f$ cancels the minus sign and recovers the moment against $f$.
The identity map in `AngleModes.expansion` encodes this inversion.

`AngleModes.column` is complex linear in the dotted argument by direct
testing. `ProbeWard.local_displacement` derives the projected angular
finite-part identity using one scalar finite part, separating probes
and a vanishing error per fixed test. It needs no derivative of a
Wilson remainder.

## Remaining obligations

The signed external transfers on single fields and pairs are inputs.
For each probe, `AngularTranslation` requires the weak derivative
formula eventually for all fields, generators and continuous tests
at one common threshold. These laws and the continuous spherical
correlators need realization on the physical sector.

General generating flows can give a different sum of squares from the
round sphere Laplacian. A physical application must justify the chosen
flows, coverage of the required nonconstant coefficients by the finite
modes, and stabilizer covariance. The projected identity alone supplies
no pointwise control of omitted modes. The tested expansions, agreement
of the mean coefficients in `ProbeWard.reads` and the weighted spacelike
trace also remain inputs.

Signed 2026-12-28 04:02 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
