# Selections and comparison

The order of the quantifiers matters in the time bound.
[`Reads`](Readings.lean) asserts a pair of increasing index maps
$p,c$ and intermediate functionals $B_i$. For **each fixed**
ordered word $W$,

$$
 \begin{aligned}
 C_{p(i),c(N)}(W)&\ \longrightarrow\ B_i(W)
                   &&(N\to\infty,\ \text{for all sufficiently large }i),\\
 B_i(W)&\ \longrightarrow\ S(W) &&(i\to\infty).
 \end{aligned}
$$

Here $C$ is the massive ordered expectation with its exact means.
The period tail may depend on $W$. In the large-time proof we
compare the desired entry to the two endpoints at finite period,
before using convergence on three fixed words. We never assume
convergence along the moving seam.

## When a selection is supplied

For a selected ordinary limit and pointwise agreement on
separated words, [`reads_of_selection`](Readings.lean) reuses
both index maps and the same intermediate functionals.
[`modulo_leaf`](Modulo.lean) then gives
`FieldNodes.ReflectionPositivity` on the programme. If there
are no selections this implication has no existence content.
The extra bound in [`Construction`](Components.lean) is used
to produce a selection.

## When subsequences have to be constructed

[`Shared`](Common.lean) uses the signed estimate for all
finite families and the filled-torus estimate on the same
massive trajectory. It chooses the cutoff and period indices
once. The resulting ordered limit has positive matrices on
all axes and a conditional theorem for all compatible point
kernels. [`Full`](Common.lean) is stated for exact agreement
and the parity consequence. [Descent](descent.md) permits
agreement modulo null fields when the point and rotation
hypotheses hold. Existence of a smooth representative is not
asserted.

## At zero mass

[`Transfer`](Components.lean) uses `AgreesAtZero` with
a spanning set of massless generators and the centered comparison from [the preceding result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/comparison.md)
and agreement of the massless ordinary and ordered correlators.
These assumptions pass to fixed words in an iterated limit.
They suffice for the time reflection clauses of the selected
limit. They do not imply that a single finite period tail works
for all words at zero mass. In particular the result does not
establish `ReflectionPositiveO` there.
