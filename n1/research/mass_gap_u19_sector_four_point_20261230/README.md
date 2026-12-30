# Two tests for the vacuum sectors of the lattice limit

[Question and scope](task.md) · [Fourth cumulant](proof.md) ·
[Logarithmic running](running/proof.md) ·
[Joint Lean theorem](running/Result.lean) · [Reproduction](replay.md)

A nonzero cumulant of a mixture can arise solely from mixing
Gaussian states. We give a way to certify a nonzero cumulant
**within almost every component** of every allowed decomposition.
The extra observations in the mixture are seven reflected
squares. We also obtain the four cyclic two-point limits needed
to exclude two other classes of free fields. Both tests use the
same selected theory.

This gives a conditional answer to the sector question in
[#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8201540792).
It addresses the two parts of the optional
[nonfree clause](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/NODES.md).
Construction of the lattice limit remains open.

## What is proved in Lean

The joint theorem [`SectorRunning.verified`](running/Result.lean)
has the following type after unfolding `SectorRunning.Claim`.

```lean
∀ P : Programme, Approximation → TwoPoint → Products →
  P.Tie → P.FieldOperators → P.LorentzRestored →
  RunningInput P → ShortDistanceInput P → P.NonfreeSectors
```

Its conclusion is the original [node](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L415-L435).
For each selection with vacuum energy zero, and **each**
allowed decomposition of the resulting mixture,
almost every sector lies outside `GaussFour`, `MajoranaPair`
and `Canonical`. These are three specific tests on the
dimension-three fields. Other free constructions can escape
all three. See [the scope of the definition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/NOTES.md).

* [`grid_cumulant`](Bridge.lean) needs `Products`, the three
  programme nodes and `ShortDistanceInput`.
* [`grid_running`](running/Nodes.lean) needs `Approximation`,
  `TwoPoint`, those three nodes and `RunningInput`.
* [`finalNonfree`](running/Conclusion.lean) displays **all**
  remaining premises for the conditional lattice theorem,
  including compactness, disintegration, uniform bounds,
  the supercharges, the anomaly and the chiral ring.

## First test, a nonzero connected function

Take four dimension-three gluino bilinears, with chiralities
$+,-,+,-$. Smear each against a difference of spatial translates
of the same bump. Every sector mean then vanishes, even in a
vacuum with a condensate. After the ordered limits in the proof,
the seven readings for $0123,01,23,02,13,03,12$ tend to
$$
 (748/81,\ 3,\ 3,\ 0,\ 0,\ 1/243,\ 3).
$$
The seven reflected readings tend to the respective absolute
squares. The sector variance bound therefore forces the same
seven limits along **one subsequence** almost everywhere.
The limiting connected value is
$$
 \frac{748}{81}-3\cdot3-0\cdot0-\frac1{243}\cdot3=\frac29.
$$
It follows that almost every sector already violates the
Gaussian identity at a finite choice of compact test functions.
The value $2/9$ is for this normalization and these ordered
limits. The finite-cutoff values may differ.

## Second test, the logarithms of six fixed fields

Let $r,s$ decrease to zero with $s/r\to0$ and
$\log(1/r)/\log(1/s)\to1/2$. Use two mass bilinears and four
axial bilinears. For their connected two-point matrix $G(x,y)$
on the Euclidean time axis, write
$$
 D_d=\operatorname{diag}(\log(1/d),\log(1/d),1,1,1,1),
 \qquad H_d(x,y)=d^6 D_d G(x,y)D_d.
$$
We get the following simultaneous limits with the field
normalizations of [the matching calculation](running/matching.md).

| Matrix | Limit |
|---|---|
| $H_r(0,2r)$ | $I_6/64$ |
| $H_r(r,2r)$ | $I_6$ |
| $H_r(0,r+s)$ | $I_6$ |
| $H_s(r,r+s)$ | $I_6$ |

The input readings are smeared. Positivity for a common radial
bump bounds the **point** values between two smeared readings
at slightly shifted separations. Polarization recovers the
complex entries. The same four limits survive the subtraction
of vacuum means within each sector.

## Where the hypotheses enter

The three [programme nodes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean)
are supplied. For the other inputs, the following distinction
matters.

* The [product approximation](spectral.md) and
  [positive-energy argument](running/positivity.md) give paper
  proofs of the three continuum facts `Products`, `Approximation`
  and `TwoPoint`. Lean takes those facts as hypotheses.
* [`ShortDistanceInput`](Short.lean) and
  [`RunningInput`](running/Nodes.lean) ask for nested limits of
  **finite-lattice** readings in the mixture. Neither quantifies
  over sector decompositions. The [joint matching argument](running/matching.md)
  obtains these limits on paper under an explicit identification
  of the renormalized fields and schedule with the earlier
  short-distance construction, including the physical adjoint.
  Establishing that identification on every relevant selection
  of an actual programme is still required.
* [`massless_reference`](running/Reference.lean) allows both
  estimates to be made against the same zero-mass reference
  given a comparison. A [separate check with #2045](running/positive.md)
  transfers the terminal conclusion to strictly positive masses
  once a witness exists.

## Relation to the other sector construction

The [parallel construction in #2057](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2057)
also targets [both sector nodes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb55e93d6e043db64faf7c08a14ee6ae244dde55/n1/research/mass_gap_u19_physical_sector_20261230/Interaction.lean#L33-L45)
in a larger programme. Its [four-point test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb55e93d6e043db64faf7c08a14ee6ae244dde55/n1/research/mass_gap_u19_physical_sector_20261230/Cumulant.lean)
uses a grid of spatial displacements and a
[finite difference of Wick values](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb55e93d6e043db64faf7c08a14ee6ae244dde55/n1/research/mass_gap_u19_physical_sector_20261230/Wick.lean).
Here the seven moments of balanced fields include the six
two-point terms explicitly. The fraction $2/9$ comes from
bringing the original four centres onto one time axis and
sending the compensating translates far apart. It has a
different test and normalization from the finite difference.

The [four pairs and their scales](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb55e93d6e043db64faf7c08a14ee6ae244dde55/n1/research/mass_gap_u19_physical_sector_20261230/Scaling.lean#L40-L44)
agree in the two running tests. The target here is the special
case $M=I_6$. [That formulation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb55e93d6e043db64faf7c08a14ee6ae244dde55/n1/research/mass_gap_u19_physical_sector_20261230/Distances.lean) uses
point readings and reflected point readings of the mixture.
Our [lattice test](running/Finite.lean) uses compact smears and
two different time shifts. The passage to points is part of
our proof. Both approaches use extra observations to control
fluctuations between sectors. Neither PR is imported by the
other.

## Reading guide

| Question | Argument | Key Lean files |
|---|---|---|
| Why do first moments fail and squares work? | [Variance and common subsequence](proof.md) | [Second](Second.lean), [Cumulant](Cumulant.lean), [Closure](Closure.lean) |
| Are the four real-spacetime tests common to all rows? | [Joint approximation](spectral.md) | [Products](Products.lean) |
| Where does the normalization come from? | [Fermionic calculation](calculation.md) | [Bare](Bare.lean), [Match](Match.lean), [Residual](Residual.lean) |
| Why do displaced and reflected terms factor in the limit? | [Separation](calculation.md) | [Factor](Factor.lean), [Split](Split.lean), [PointTest](PointTest.lean) |
| Are bounds uniform in the bump or the separation needed? | [Order of limits](schedule.md) | [Bumps](Bumps.lean), [Short](Short.lean), [Bridge](Bridge.lean) |
| What changes for a residual mass? | [Reference comparison](schedule.md) | [Reference](Reference.lean), [Sea](Sea.lean), [Schedule](Schedule.lean) |
| How are all the matrix entries synchronized? | [Variance for polarized rows](running/proof.md) | [Truncation](running/Truncation.lean), [Simultaneous](running/Simultaneous.lean), [Sector](running/Sector.lean) |
| Why does smearing give point values? | [Radial transform](running/positivity.md) | [Disk](running/Disk.lean), [Timelike](running/Timelike.lean), [Enclose](running/Enclose.lean) |
| How is the exact running witness obtained? | [Cyclic limits](running/proof.md) | [Cyclic](running/Cyclic.lean), [Subtract](running/Subtract.lean), [Running](running/Running.lean) |
| Can one normalization be used for both tests? | [Six matched fields](running/matching.md) | [Transport](running/Transport.lean), [Reference](running/Reference.lean) |
