# Scope review of the Euclidean pole estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 162e4a21d9930fc40491adf70272b8c43f1c0bba

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the ten additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `506a58ceb8ca7b9d1123cfef9b1307294597c0ae` through
[`162e4a21d9930fc40491adf70272b8c43f1c0bba`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/162e4a21d9930fc40491adf70272b8c43f1c0bba),
tree `e6ae6dfd2cf615883555aec8cd8394fbf226170d`,
`XuGap` subtree `270524d93e1b6221167b4b906552618623a061dc`.
All feed `EuclideanGap`. I matched 15 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices A.1, B.3 and C.1, especially TeX lines
1203–1212, 1257–1267, 1634–1652, 1669–1684 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [EuclideanGap](XuGap/EuclideanGap.lean) | `da391f08741203c3ee8fe9b25523b0431a571658` |
| [ExteriorSpace](XuGap/ExteriorSpace.lean) | `20981d5dd02ef91dd7f881183fa84972cc90051d` |
| [OrbitControl](XuGap/OrbitControl.lean) | `9a870dc697e107b753877898e5eb60c9cc221fcd` |
| [OrbitSamples](XuGap/OrbitSamples.lean) | `15287a57e6bbf859eed705d7d74c823660010ccf` |
| [PairedOrbit](XuGap/PairedOrbit.lean) | `fe352fc3c365d69fece243448c20fcd6bfa55ba4` |
| [PoleDifference](XuGap/PoleDifference.lean) | `c283eb01207e853afd1b9ce59ae492c3b6247d95` |
| [PoleEstimate](XuGap/PoleEstimate.lean) | `54256e336da234f49c004424a61a64120cdd931e` |
| [PoleOrbit](XuGap/PoleOrbit.lean) | `46abc5eeb6599043cd24f532700e1902725ebff6` |
| [PolePower](XuGap/PolePower.lean) | `6ebeb006c8b95ca504d3cbeef67fec8be49dca3a` |
| [PowerTuple](XuGap/PowerTuple.lean) | `225194c922b2ce17b83c74e0090bdf58cd58d78c` |

## Measured orbit

`FiniteOrbit` asks for a finite expansion with continuous coefficients
for each inverse-rotated field. Sampling a basis of the span of products
of coefficients gives `FiniteOrbit.paired`. Each sample uses one
rotation on both slots. The identity holds for every ordered bilinear
observation and preserves the order of odd fields.

Exact eventual covariance on slot units and independence of the radial
germs give covariance of each row. Bilinearity then gives covariance
of the entire series at every radius. Equality up to an asymptotic
error would need a further argument. `PoleOrbit.remainder` pulls back
the spectator, inverts both field rotations and retains the same
radial weight. The half separation lies below both support radii.

For each original probe, `testSpaces` places all its pullbacks
continuously in one complete space with countably generated uniformity
and a common positive separation radius. `ExteriorSpace` realizes
the actual single and paired readings there by continuous linear
functionals for every sufficiently small separation. `powers` applies
to every probe in that space and each fixed rotated ordered pair.
Exponents, constants and starting times may vary.

`PowerTuple` combines finitely many such bounds for each tuple of
tests. The tuple of sampled coefficients times the pulled-back test
has compact image. The previous Baire argument applies on the finite
product. Surjectivity onto the sphere suffices to obtain `FixedShape`
without a continuous choice of lift. `MultipletChart.gap_from_pole`
uses this deduction for the collision list and invokes the earlier
conditional gap theorem.

## Physical scope

The common test space is a substantive input. `EuclideanSpectators.read`
includes exact buffered point-word observations. Moving point masses
would lie outside an ordinary smooth fixed-support test space. A
completion containing them would require pole powers for every test
in that completion. One route to justify detection with smooth
spectators is to recover each point-word reading by a limit of
separated smooth probes and pass equality through the limit.

The proof still assumes compatible Euclidean observations, rotations,
finite field orbits, a common Wilson table and its pole estimates.
Physical spin transport, the surface remainders, the multiplet and
stress identities, locality and normalization also remain inputs.
Their realization in the same sector requires separate justification.

Signed 2026-12-28 06:25 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
