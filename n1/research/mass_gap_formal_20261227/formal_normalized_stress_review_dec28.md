# Scope review of translation normalization from a single time profile

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 13 additions in `n1/research/mass_gap_formal_20261227/XuGap`
from `8ab5b6903c8b21f151f51f977616492c30955777` through
[`6747ad9c67219d6d69b2f861710d0ade54ea0312`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6747ad9c67219d6d69b2f861710d0ade54ea0312),
tree `efa5d0ea3ce48929ef12d818a6394a22f746a41b`,
`XuGap` subtree `dfe164eb2b46467ef48a5645a279431162783f27`.
All feed `NormalizedStressGap`. The 25 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 7–8 and Appendices C.1 and E.1, especially TeX lines 1090–1106,
1203–1213, 1708–1722 and 2157–2179, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [FixedProfile](XuGap/FixedProfile.lean) | `9c3ddac64a0fdaf237f5032bae363479361319b0` |
| [FixedWall](XuGap/FixedWall.lean) | `f9c3aadadb08feafbbc01f6a67a07351ddc91c0f` |
| [NormalizedStressGap](XuGap/NormalizedStressGap.lean) | `5c8b3c57b25efacc9823c63008eb8b4c37c51c6f` |
| [ProfileChange](XuGap/ProfileChange.lean) | `ac2ec982c3c66965b57b1c4a20a611025c115a5b` |
| [ProfileWall](XuGap/ProfileWall.lean) | `76c630be688c3a9c83556dfc228468ba1764f034` |
| [StressRealization](XuGap/StressRealization.lean) | `e31d13f40c2e4ab536a5709d83a49267eb298d04` |
| [TimeLift](XuGap/TimeLift.lean) | `3796b8ba47585a683160dcf531738316ddfaa02f` |
| [TimePrimitive](XuGap/TimePrimitive.lean) | `aad416cd725d5ab86869a8ee5f560f17bd2dfd87` |
| [TranslationLimit](XuGap/TranslationLimit.lean) | `26e41e9ad2762e93e5cf81040bde860991f34f9c` |
| [TranslationProfiles](XuGap/TranslationProfiles.lean) | `e12a2eb584f1958000ff1086f395f6181d49a83c` |
| [TranslationStable](XuGap/TranslationStable.lean) | `66aa71828bcbadc703ed838b9236108edcb1cb70` |
| [WallConservation](XuGap/WallConservation.lean) | `dab47b98140fa8ea98918c1d3fe06b40ba229f56` |
| [WardAdjoint](XuGap/WardAdjoint.lean) | `fb7080904adb6c66f986aa9148f80963895ec2e8` |

## What the weak limit fixes

For every compact field smear $A$, component $j$, real cut $d\ge0$
and pair of vectors in that band, `translationLimit` assumes convergence
of the matrix element of $i[T^{j0}(\chi_n\theta'_1),A]$ to that of
$i[P^j,A]$ along integer radii. The spatial sign of `raisedP` agrees
with the raised stress. Only the tail $n\ge1$ matters, where the tests
are compact. This is a physical Ward normalization input. Conservation
and locality alone do not set its value.

For a probe supported in `localCone` of radius $r$, the commutator at
any real $R\ge1$ with $R>r$ equals that at every larger radius. The
difference of the two fixed-profile tests has compact support in the
spacelike region $|t|\le R$, $\|\mathbf x\|\ge2R$. Thus the scalar
limit determines every same-band matrix element exactly. Both
commutators have formal adjoints. `core_from_bands` exhausts the output
cut with fixed finite-energy input, then uses the adjoints to exhaust
the input cut. This yields equality on the smooth core without assuming
bounded charges or a uniform convergence rate.

## Profile independence and composition

Changing the spatial wall at fixed radius costs a spacelike shell.
Subtracting $\theta'_1$ from any allowed normalized time profile gives
a smooth zero-integral function with a primitive vanishing outside
$[-R,R]$. After multiplication by the wall, conservation removes the
temporal correction and locality kills the wall derivatives. The
eventual radius is uniform over profiles and components for each
compact probe. Only commutator action is identified.

`StressNormalization.realize` uses the same chart's stress and axial
current, with even stress entries, conservation, the limit above,
chart parity, tensor matching and the allowed star phase.
`MultipletChart.gap_of_physical_stress` supplies this system to
`gap_of_surface_tests`. The spectral conclusions remain conditional
on the other inputs, including the nonzero stress coefficient and
supersymmetry identity, adjoint data, locality, Ward laws, rotation
and lift data, and ordered Wilson and surface estimates. Their common
physical realization and the lattice construction remain open.

Signed 2026-12-28 04:52 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
