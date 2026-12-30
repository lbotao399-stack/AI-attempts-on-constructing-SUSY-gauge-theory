# Reflection of ordered Majorana words on the comparison lattice

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [the lattice theorem #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC. [Scope, route and pinned inputs](task.md).

**What is proved.** Put a finite list of the ordered test words of
[`ReflectionPositiveO`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L88-L98)
strictly inside one half of a torus. Shift all test functions by
$-a_N e_\mu/2$ so that the reflection exchanges adjacent sites.
Use the original smeared field polynomials, their ordered contact
terms and the averaged scalar coefficients. Read them against the
Wilson heat state of [Gram plane (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md#L11-L58)
with the SU(2) link integral. The matrix of reflected products
is positive semidefinite for every sufficiently fine lattice.
One cutoff threshold works for **all** nonnegative auxiliary gauge
couplings and heat times and **all real** comparison masses.
The theorem allows odd words and linear combinations of both parities.

[`MeanCriterion`](MeanCriterion.lean) is the entry point.
Its four [coefficient conditions](PhysicalHeat.lean) are covariance
of the field coefficients, the reflection on labels, the formula
for the averaged scalar, and the corresponding reflection on its
coefficients. Construction of an interacting trajectory satisfying
the renormalization requirements remains open. The underlying
finite theorem [`Microscopic`](Result.lean) also works for general
supported Majorana polynomials on any even box of side at least four.

**How close this gets to the physical claim.** The test polynomial
is the *same* in two explicit integrals, [`originalRead`](CommonInsertion.lean)
and [`heatRead`](WordHeat.lean). The first uses the sharp massless
overlap Berezin integral. The second uses the paired comparison
state. The gauge couplings may differ. For the physical conclusion
one still needs a physical diagonal bound and an estimate of the
integrated difference on the scale of the full physical vacuum,
or the more flexible two-level history estimates described below.
[`NumberData.transfer`](MeanCriterion.lean) proves the **conditional**
implication with conclusion `LatticeDag.Ordered.ReflectionPositiveO D`
on the original coordinate plane. There is no assertion of sharp
reflection positivity at a finite cutoff.

## Reading the proof

| Question | Entry point | Details |
|---|---|---|
| Which field order and sign give a positive matrix? | [`Experiment.psd`](Experiment.lean), [`high_entry`](HighPlane.lean) | [Finite integral](plane.md) |
| Does a nonzero odd singlet qualify? | [`triple_supported`](Baryon.lean), [`triple_nonzero`](Nonzero.lean) | [Odd words](plane.md#odd-words) |
| How do coincident generators and separated fields fit together? | [`contact_reading`](WickOrder.lean), [`same_ket`](SameKet.lean) | [Contacts](fields.md#contacts) |
| Is support proved for the actual fields with derivatives? | [`gauge_word`](GaugeSmear.lean), [`physical_fine`](StrictFields.lean) | [Stencils and links](fields.md#stencils-and-links) |
| How does the lattice reflection act on the smearing? | [`joined_link`](LinkWord.lean), [`heat_experiment`](WordHeat.lean) | [One experiment](fields.md#one-experiment) |
| Where is the limit used? | [`AtPeriod.forms`](Reflection.lean), [`heat_transfer`](HeatApproximation.lean) | [Transfer and estimates](comparison.md) |
| How can the two expansions differ? | [`FixedEstimates.transfer`](FixedEstimates.lean), [`analytic_reflection`](ReflectionTarget.lean) | [Two retained levels](comparison.md#two-retained-levels) |
| What was checked by Lean? | [`verified`](Result.lean), [verification instructions](replay.md) | [Rebuild](verify.py), [audit](audit_build.py) |

The full proof has 222 local modules, including 698 theorems.
It uses the [twisted vacuum work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u05_twisted_vacuum_20261230/README.md)
for the Wilson frame, link measure and anticommutation relations.
The finite reflection theorem here concerns the all-antiperiodic
auxiliary integral. The magnetic partition function comparison is
a separate result. No U1 leaf or score is changed by this work.
