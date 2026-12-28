# Scope review of small rotation lifts and spectator fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 13 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `85cd2fb2b3821c15719423d753fb53494ad994ee` through
[`bbff337a02b5854c29f0ec92b15225cc1f84b84b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbff337a02b5854c29f0ec92b15225cc1f84b84b),
tree `5467be7ab85b9d1fd192720e63768a8e2eaed8bc`,
`XuGap` subtree `2dbefdff7846b460da0a96da26b3684cc6d474b4`.
All feed `SpectatorGap`. The 25 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices C.1–C.2 and D.2, especially TeX lines 1203–1213,
1708–1722, 1815–1847 and 1975–2002, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ActionContinuity](XuGap/ActionContinuity.lean) | `4277771e87c36abf38fc806efdb5bd37c97566f9` |
| [CompactLifts](XuGap/CompactLifts.lean) | `70144e9f1a3185f2cbc0e8f2946e47501afd1216` |
| [LocalChoice](XuGap/LocalChoice.lean) | `6fbc260a63b9ba1ad65f6c3386171d251487debc` |
| [LocalRotations](XuGap/LocalRotations.lean) | `5303db673e3be80cfa08e22a32c89be5503a4ca6` |
| [MeasurablePatch](XuGap/MeasurablePatch.lean) | `9686af62e17870f0292aa34a1060b3af6b27191d` |
| [MomentumContinuity](XuGap/MomentumContinuity.lean) | `f78663fa2f20efd6992513e5e42bc5db369dfe9c` |
| [PositivePatch](XuGap/PositivePatch.lean) | `54b533c52d34b48caefe1400e55632224fe575d9` |
| [ProperTurn](XuGap/ProperTurn.lean) | `0fb5c53c7fab94d90e724132f09179750a10f661` |
| [RotationDomain](XuGap/RotationDomain.lean) | `43f35218dba31723730d0ea6f6b15986d4a8a3f8` |
| [RotationPatch](XuGap/RotationPatch.lean) | `ad9df4a2f7da1517c665665187794b1044fc12a2` |
| [SpectatorGap](XuGap/SpectatorGap.lean) | `c37d961a2dda45c2572ab0293337cb4ad48266fc` |
| [SpinCap](XuGap/SpinCap.lean) | `f1b9c899c422b871e5122b66ef7e0f85c2546ca1` |
| [WardSpectators](XuGap/WardSpectators.lean) | `d4196ce571164cc9c4be15ec3f085d3c77807faf` |

## The rotation argument

`SpinKinematics.has_cap` uses the measurable momentum action of the
given locally compact second countable group and the sector's lifts
of all proper spatial rotations. For each momentum, countably many
measurable patches cover the group. The closed target condition can
be tested on a countable dense subset of each basic set. Steinhaus
applied to a positive Haar measure patch proves orbit continuity.

The proper rotations form a closed complete space. Baire gives a patch
of rotations whose lifts belong to a single small translate. For
$R$ in its interior, the family $R\circ\mathrm{capTurn}(z)^{-1}$
remains in that patch near zero. Left multiplication by the inverse
lift of $R$ gives the required inverse cap action near the identity.
Both reflection normals stay nonzero and their determinants multiply
to one. A decreasing neighborhood basis and a finite choice of levels
at each nonzero argument produce one section continuous at zero.

The section need not be continuous or measurable elsewhere. The
existing `VacuumOrbit` argument needs strong continuity at zero and
pointwise covariance and locality on the disk. Its angular averages
use finite grids, so these properties suffice.

## Spectators and limits

`gap_with_spectators` takes `WardLocality` directly. Each compact
generating smear's graded variation must lie in the finite linear span
of smears supported in the same region. Generators outside the point
chart may satisfy this condition independently. Cyclicity, the stress
charge law and bounded locality still concern the full sector. The
vacuum projection and mass threshold use its original joint spectrum.

The rotation section is discharged. The harmonic continuation in
`OrbitalLift`, the tensor data, Euclidean and physical expansion
hypotheses, chiral identity and stress normalization remain separate
inputs. Their common realization and the construction remain open.

Signed 2026-12-28 05:10 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
