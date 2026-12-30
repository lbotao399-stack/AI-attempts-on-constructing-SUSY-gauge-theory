# Getting the comparison from the short-distance estimate

This is the paper application of
[Schedule short distance, (3), (4), (8), Theorem 1 (9) and the proof of Theorem 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md),
called Short below. It uses the common schedule, all four
antiperiodic spin signs, the adjoint Majorana triplet and the
original gauge measure. Short is a zero-mass result conditional
on the packets and November inputs cited there.

## 1. Scope of the implication

Fix a programme $P$. Suppose `Tie`, `FieldOperators` and
`LorentzRestored` hold. For **every** selection $s$ with
`EnergyZero` in the limit make the following identification on
the dimension-three fields.

1. The time-ordered, mean-subtracted Schwinger values at the
   reference mass are the centred values of the common schedule
   to which Short applies, with the same labels and change of
   units (4). It suffices to know this for products of no more
   than eight such fields on pairwise separated supports. The
   reference can be the programme itself at zero mass or the
   comparison family in §5.
2. In the mixture the adjoint on these labels is the physical
   reflection. More exactly the two opposite transported chiral
   labels below are exchanged after reading them in the mixture.
   This is the convention of
   [Schedule operators §1, Theorem 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
   and [`Built.star`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L393-L407).
   Equality modulo the kernel of the reading map suffices.

Under these hypotheses and the comparison when needed,
`Programme.CumulantSectors` holds. The proof of this last
implication uses no hypothesis on the pure sectors beyond
`Decomposes`. Sections 2–4 prove the particular
[`Schedule`](Schedule.lean) comparison on paper. The
[spectral argument](spectral.md) supplies the other input
`Products` on paper. [The sector proof](proof.md) explains
the Lean deductions.

The identification in item 1 is an interface with the actual
construction. `Tie` alone says that the selected limits equal
the Euclidean values of a mixture. It does not name Short's
renormalization. In particular this argument does not turn
an unrelated choice of coefficients into Short's fields.

### Selections and further extractions

For a fixed reference $s$ it suffices that a further extraction
gives the required identification **on its selected words**.
Indeed a convergent cutoff sequence has the same limit along
a further subsequence. The same holds at the period step.
At each fixed $q$ the additional coefficient matrices can thus
be obtained on a further extraction without changing any of the
original ordered readings. For all the $q$ used here take the
countable diagonal of Short §1. If the reference trajectory
already converges on all ordered words then all selections have
the same values there. Applying the argument to just one
unrelated trajectory with the same limiting bare parameters
would be insufficient.

## 2. Which fields are used

By [the actual label definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L128-L143)
the filtration counts twice the canonical dimension. At level
six the lowest gauge-invariant matter fields include the two
singlets [proved in Bare.lean](Bare.lean). There are no lower
labels with derivatives of the profile at this dimension, by
[`labelsUpTo_five`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Bilinear.lean).
The label space excludes scalars. The subtraction of one-point
values is treated separately.

Take any sequence of sufficiently deep interior levels of
increasing plateau index in Short §1. Write $q$ for such a level,
$a_q$ for its spacing, $r$ for the common reference level. Put
$$
  I_q = a_r^{-4}\mathcal L_{q,r}^{-1}E_q,\qquad
  V_{i,q}=\pi^2 I_q M_{p_i},\qquad p_i=+,-,+,- .
$$
Thus $O(V_{i,q};f)=\pi^2 O^{[q]}(e_q(M_{p_i});f)$.
See also [Schedule symmetry, Theorem 3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L148-L154).
The matrices at this weight act inside the dimension-three
space. Extend the linear map $\pi^2 I_q$ arbitrarily from this
subspace to the full label space, for example by zero on a
complement. This gives the `change` and `filtered` fields of
[Lift](Lift.lean). Only the two specified directions are used.
The map is the same for all profiles and separations at that
level. No limiting fixed mixing matrix is required.

Reflection of the free mass pair follows from
[Plane (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md#L79-L97).
By the proof of Theorem 5 of Short, reflection of the normalized
fields is exactly the one of the free labels. Item 2 therefore
gives `Lift.adjoint` with phase one. A common real sign also
works by `Lift.even`. The interchange happens **after** the
reading map, as required by the graph.

## 3. Fixed profiles

Fix $R=n+1$ and a positive integer $k+1$. In the coordinates
of [the free calculation](calculation.md) take one nonnegative
real radial $C_c^\infty$ function with integral one supported
in the ball of radius $1/(16(k+1))$. Use its translates around
the 16 points indexed by four sites, two displacement choices
and two time halves. Pass to physical points by the map
$(t,\mathbf x)\mapsto(t,-\mathbf x)$, which preserves volume.
On each positive site take the undisplaced bump **minus** the
displaced one. On the negative sites take reflected conjugates.

At level $q$ use exactly $f^{(q)}(x)=f(x/a_q)$, with centre
zero, also for the difference. There is no Jacobian prefactor
here. This is the profile convention of Short. The translated
part is a spatial translate by $a_q$ times the chosen physical
displacement. Each of the seven rows and its reflected double
has strictly increasing Euclidean times across supports. The
minimal time gap before dilation is at least $1-2/16$.
Hence these are [`Profiles`](Packet.lean).

For this fixed choice of $R,k$, all supports lie inside a fixed
ball and every required $C^m$ norm is finite. A fixed bound
for the finite list can be divided out and then restored by
multilinearity. The plateau index eventually covers this ball,
margin, number of fields and dimension. Therefore (9) of Short
applies with a vanishing error to all fourteen words and all
their subwords. The maximal length is eight. This limit is taken
**before** shrinking a bump or increasing $R$. No estimate of a
Schwartz seminorm uniform in $R,k$ is used.

The one-point value tends to zero by (9) for one insertion
and Wick ordering. Every other subword stays bounded by (9).
Expanding the product of centred insertions, every correction
contains at least one of those vanishing means. This gives
the same free limit for the exact subtraction in
[`Renormalization.field`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L85-L102).
The argument also works if the one-point terms are already
zero. It avoids any assertion that the sum of a spatial
difference on a finite mesh is exactly zero.

## 4. The probability measure and the first limit

Let $b_k$ be the product of the 16 probability measures of
the individual **unsigned** bumps in the coordinates of the
calculation. This is a measure on `Frame`. For a given term of
a row use one position for each bilinear. Its two fermion
letters share that position. A reflected insertion has its
own independently integrated position. Unused coordinates
integrate to one. The minus signs for displaced vertices occur
in `prefactor`, outside the measure.

Every opposite-chirality pair is separated on the entire
product of these closed supports. On one half this follows
from the time gap for different sites and the common chirality
at a single site. Between halves it follows from the positive
distance to the reflection plane. The kernel is continuous
there, as are the finite pairing sums. The integrals are finite.
The supports shrink to the chosen frame in the product metric.
These facts give [`Bumps`](Bumps.lean). Termwise Wick evaluation
and Fubini now identify the vector of free limits with
`donorMeans b k`. In the reflected entries only the real part
is needed. [`donor_observe`](Match.lean) proves the equality
with the kernel used for the limit.

For fixed levels and profiles the two selection limits are
part of [`Selection.limit`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean#L36-L52).
The argument above takes $q$ to infinity **after** both.
[`grid_iff`](Short.lean) proves the exact equivalence with
the successive eventual bounds at finite lattice size. Period
and cutoff thresholds are allowed to depend on $q$ and the
packet. This proves the desired reference estimate.

## 5. Where positive mass enters

There are two sufficient routes to move the argument to positive
mass. Both keep the full centred correlation functions on each
selected packet.

* [`Near`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Mean.lean#L109-L112)
  on `Xi.corrA` gives convergence of the difference for every
  fixed separated word at every sufficiently large period.
  [Comparison.lean](Comparison.lean) constructs a selection for
  the reference renormalization with the **same** periods,
  cutoffs and Schwinger values. [Reference.lean](Reference.lean)
  proves equivalence of the two packet estimates. Only finitely
  many labels per fixed $q$ are tested.
* [`Sea`](Sea.lean) is a sufficient set of inputs for this
  `Near` condition. It uses
  [`near_massZero`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/MassZero.lean#L153-L161),
  including the actual vacuum divisors, spanning hypothesis,
  scalar homogeneity, separated-word bounds and `MassComparison`.
  Thus one may instead check the reference schedule in §4 and
  use `Schedule.compared`.

In the free choice of mass in [#2045](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2045),
[`PositiveMass.both`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c523d728f443c6dbb6e438d39e7cafeb949d722/n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive/AllLabels.lean)
includes `Uniform` on the centred plain family.
[`Uniform.near`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c523d728f443c6dbb6e438d39e7cafeb949d722/n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive/FiniteWords.lean)
has precisely the first route's conclusion. This is an optional
way to supply that input, outside the pinned Lean build here.
The identification of the other programme data must still hold.

For a trajectory with mass **prescribed** as in
[#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628) the proof here does not derive
`MassComparison` from bare continuity. It needs the corresponding
estimates at that mass or the direct short-distance input.
Likewise the short-distance argument makes no assertion about
an arbitrary sequence of trajectories that happens to have the
same continuum mass.
