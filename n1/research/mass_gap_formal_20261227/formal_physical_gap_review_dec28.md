# Scope review of the adjoint circle and the conditional sector gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 stays open. No lattice credit.**

I reviewed the 21 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `76ed882d06686a61d0bec94c1e54267afd5af29c` through
`2c879f87658d5205dc701abafd8b7dbe94621903` and
[`36ed29a85b0b386c1b44f235786eaea7636674d1`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/36ed29a85b0b386c1b44f235786eaea7636674d1),
tree `2433c4017fecb5dc3b2fe53d9d9c8df0eba488d1`,
`XuGap` subtree `c9e951eaa9a71d8bea72f50246989f783db309de`.
I traced both imports of `PhysicalGap` and matched all 58 distinct
theorem reports against the existing direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 4–8 and Appendices C.2–C.3, D.1 and E.1, especially TeX lines
800–815, 1044–1088, 1173–1218, 1789–1944 and 2133–2178, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AdjointTurn](XuGap/AdjointTurn.lean) | `90d05e9ec24aefe7abdea5b2a3a3bc2567fbdfa0` |
| [BackError](XuGap/BackError.lean) | `9b661c4df4cb8c3d3d0d190860b8b8b99f21510f` |
| [BackwardMotion](XuGap/BackwardMotion.lean) | `859eb81e603786faec4b796fa74ae765e045db76` |
| [BothCircles](XuGap/BothCircles.lean) | `bc8afdb2b092241be343e929ea6fcf2bbdd1804c` |
| [CurrentReality](XuGap/CurrentReality.lean) | `dbfd909b3910496a30d81fd928d1f17cb5ea6c09` |
| [NullAdjoint](XuGap/NullAdjoint.lean) | `a72fd3d774a464f6213fdb655405b31dadd6335d` |
| [OrbitReality](XuGap/OrbitReality.lean) | `bedb3b093e0e2fc5cf9719b246a9d7712fc97cdd` |
| [PhysicalGap](XuGap/PhysicalGap.lean) | `80760367a5d7da2e937abac7f2169bc5ce9de339` |
| [ReflectedRead](XuGap/ReflectedRead.lean) | `b9b42aa80b9820260910eaf8b8e5ae9371c03388` |
| [ReversedCharge](XuGap/ReversedCharge.lean) | `c7d59ab47d9d629132aa1f9c4092aef72d32a9df` |
| [RootComponent](XuGap/RootComponent.lean) | `76aa667c1cec3ae13e92b7cd9590da5be107a68a` |
| [RootGap](XuGap/RootGap.lean) | `6c4f574c34c987e670b53c8ad4708d8970c394bd` |
| [RootTensor](XuGap/RootTensor.lean) | `2e7707b384c0f415115c1978ca8517312440e54c` |
| [RootVariation](XuGap/RootVariation.lean) | `e6969cb3056793b0e1e7623899a70998065e453f` |
| [TestReality](XuGap/TestReality.lean) | `2a18d312d460ebd384f1596594af7284f9eb5fa3` |

## Signs and the second circle

For $\lambda=e^{i\pi/4}$, reversing the even commutator gives
$-\bar\lambda=i\lambda$. Thus the adjoint of the phased variation
is $i$ times the opposite charge variation of the adjoint. Solving
in the other direction gives $-i$ in both inner variations. The
barred band charge already conjugates its polarization. The
translation derivative $i[P,A]$ commutes with taking adjoints for
the self-adjoint null momentum.

Real compact bumps give the transposed Hermitian current on each cut.
Conjugating the anomaly coefficient and the spinor then gives
$A_+(u)^\dagger=iA_-(\bar u)$. The reflected root is **$i\bar v$**.
It has its own inverse. The map $z\mapsto K(\bar z)^\dagger$ is
complex linear and stays fixed across a circle. The proof adjoins
the unfiltered identity first. Reflection of the second spatial
coordinate implements Pauli transposition and transports the tests,
patch condition and sites. This requires no parity symmetry of the vacuum.

Taking adjoints preserves the two stages of local approximation and
the real boost weights. `back_estimate` rederives strict timelike
vacuum bounds for the reversed unit terms, radial integral and far
endpoint. A bound on $A\Omega$ alone would leave $A^\dagger\Omega$
uncontrolled. This closes the reflected estimate and the bridge from
`RootedGradient` identified in the earlier circle review.

## Exact implication and open inputs

`gap_of_collision_inputs` fixes one sector, chart, nonzero $v$,
angular expansion, dotted data, separated probes and finite part.
Each unit spatial $w$ may have its own `UnitGradient` and `CircleInputs`.
At relative scales through one, the curl and charge give
$O(E^5s^{3/2})$. The tensor argument yields the dyadic tail and
$o(E^5)$ on the vacuum after removing the cone contribution.
The countable field restriction serves the vacuum spectral calculation.
The operator lift and Ward iteration use the original Hilbert space.
For some $e>0$, $HP_e=0$, the range of $P_e$ is exactly the vacuum
line, and every nonzero point of the full joint support has invariant
mass squared at least $e^2$.

Section 8 still requires a common realization of the collision inputs.
These include the single-field powers, physical descent, dotted and
angular laws, rotation shell assumptions and weighted Wilson expansions
with their norm regularity. The theorem assumes spin kinematics, axial
covariance, `CapLift`, real test compatibility, field adjunction, the
symmetrized stress identity and the locality and Ward hypotheses.
`StressSystem` uses the same self-conjugate tensor labels as the
compact-test matching. Its weak hook identity, conservation and ordinary
raised momentum normalization remain inputs. Identifying its densities
and coefficient with the physical stress and axial fields requires
further work. This implication establishes neither their joint existence
nor the reduction of every premise to Xu's stated continuum hypotheses.

Signed 2026-12-28 01:22 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
