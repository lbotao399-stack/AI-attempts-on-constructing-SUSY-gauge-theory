# Scope review of centering and the uncentered segment implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 18 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `b4d0e6a99d6bbbde3fb761fd5f73efbf1c12e3f1` through
`c79e6d7007c5c1b9356979dcdbe1c5335d902900` and
[`16d7fe080d9656e00c5280143f30eabb79a7fa71`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/16d7fe080d9656e00c5280143f30eabb79a7fa71),
tree `fcaa6cd7b54ff6d89a10544d332d0c81d3397f26`,
`XuGap` subtree `948ff7dab1d2427083866c72a0960d797aaa4db6`.
All 18 feed `SegmentGap`. I matched the 62 distinct theorem names
and axiom requests to the existing direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–6 and 8 and Appendices C.1–C.2, especially TeX lines
784–848, 1009–1039, 1203–1211, 1707–1721 and 1786–1813, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [CenteredFrame](XuGap/CenteredFrame.lean) | `945913c00d98bb7f80e2f0b5e2d44bf1733008de` |
| [ChartTrajectory](XuGap/ChartTrajectory.lean) | `689d5b24d554557b84ef0a01327e361c01f32273` |
| [CurrentTypes](XuGap/CurrentTypes.lean) | `bf06e5ac81141721efd39a1e844e34dfeb0611b0` |
| [DistantPreps](XuGap/DistantPreps.lean) | `243d19ebe160f798e20161b153f695e52490c664` |
| [EvenOrbit](XuGap/EvenOrbit.lean) | `da7ea465567990524d67e28288dfbb77dc3d5791` |
| [EvenTypes](XuGap/EvenTypes.lean) | `2403d5885b3876df385a80f325285d6eda9561dd` |
| [FieldPowers](XuGap/FieldPowers.lean) | `1b42e204a4155459430ec4917c7f2996b86b3a9a` |
| [ReferencePower](XuGap/ReferencePower.lean) | `cedeb4406efa645101ffee06729b55690effd504` |
| [ScalarFrames](XuGap/ScalarFrames.lean) | `340bbd36020d38719543b54c8ea0a2ac0f00fd5e` |
| [ScalarSource](XuGap/ScalarSource.lean) | `1052288cc9341edc939019bda81ec0675e7a5f74` |
| [ScalarVariation](XuGap/ScalarVariation.lean) | `0900849732e0f6af01c2fdeb0fc28290eba92caf` |
| [SectorCenter](XuGap/SectorCenter.lean) | `9ee89a95114aa83becfaf981cf6eeaa06a806e2b` |
| [SegmentGap](XuGap/SegmentGap.lean) | `08596f7aa630942c3aa5a2c4aa4061c162bcf58d` |
| [SegmentMatch](XuGap/SegmentMatch.lean) | `303a3782a506f64861691d99de4fd78582725d04` |
| [SpaceRayTest](XuGap/SpaceRayTest.lean) | `d3b48a58749b394bbe1a2d57a9397dfb15b903a2` |
| [TwistedWords](XuGap/TwistedWords.lean) | `fdf899a00616d903182d101549b87e5f3d9ee3ea` |

## Centering on the given sector

`DistantWord` retains a second word carrying the signs acquired by
passing a fixed field through each compact smear. Finite sums use the
union of supports. This covers mixed parity sums and the empty word.
Cyclicity gives approximation of the ket in the required energy
seminorm. The adjoint of the signed word acts on the smooth bra.

I checked the negative dilation $-2\pi/\tau$, its absolute Jacobian
and the translated support. Each fixed translate eventually lies
spacelike to a given preparation along the spatial ray. This suffices
for the finite convex averages in `VacuumTranslations.far_constant`.
Uniqueness of the invariant vacuum excludes a nonzero constant for
the centered form. The prior uniform approximation and geometric
summation results then remove zero transfer on the actual cuts.
The proof needs no clustering rate.

`ScalarSource` ties the scalar to the Ferrara–Zumino smears and
specifies a scalar identity field with unit point form. Its compression
is the energy projection. Subtracting the vacuum mean preserves
parity, covariance and the descent equations. For each normalized
ray a transverse segment supplies the first descent and weight
$3/2$ current law. Finite angular division gives
$O(E^2\sqrt{\tau/E})$. Summation supplies one $O(E^2)$ bound for the
fluctuation before choosing the segment used in the final argument.

## Powers and limits of the conclusion

A fixed reference component at boost energies one and one half
forces zero mean for positive weight. Extremal spanning and the
centered even estimate yield $O(E^{j+1})$. Each supervariation adds
$1/2$ to the exponent. The mixed bracket gives one full power for
a derivative. This gives $E^2$ for vectors, $E^{5/2}$ for the current
and velocity and $E^3$ for `curlSpace`, for $0<E\le1$. The unit-scale
rotation preserves the cut, transferring those bounds to the fixed
reference fields.

`axialVector` and membership in `curlSpace` require component
representations and parity. They contain no low-energy inequalities.
Their physical realization still requires extremal covariance, including
the spin action on charges and the exceptional weight-two component.
The velocity estimate uses its descent from the full vector despite its
weight $1/2$ along the segment.

`gap_of_segments` still takes `MovingSite`, `SegmentTurn` and
`PhysicalMatch` for every required ray with one linear primitive per
spatial axis. It needs the actual nonzero mean, consistent with
$\xi=v^2\ne0$ in section 4. The derivation of uncentered matching
from common collision and Wilson data and the stress, locality and
spin assumptions of `gap_of_physical_circles` remain to be accounted
for under section 8.

Signed 2026-12-28 01:36 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
