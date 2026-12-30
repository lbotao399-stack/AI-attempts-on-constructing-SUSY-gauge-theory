# How small a mass can the construction use?

The mass can be chosen **strictly positive on every finite
lattice**, with the same limiting vacua, whenever a witness
of the lattice target exists. We also prove a stronger result
starting at zero mass. Choose **one bare mass per cutoff for
all periods**. It can be smaller than any given positive cap
and work at once for the ordered and plain fields.

[Scope and input](scope.md) · [Proof of both comparisons](Result.lean) ·
[Build and replay](../replay.md) · [At a prescribed mass](../README.md)

## Three different statements

1. [`strict_final`](Strict.lean) proves
   `LatticeGap.Final ↔ PositiveMass.StrictFinal`.
   [`strict_ae`](Couplings.lean) proves
   `LatticeGap.FinalAE ↔ PositiveMass.StrictAE`. Here the
   **increment** $d_N$ is common to all periods. The new mass
   is $m_{iN}+d_N$. An arbitrary positive cap bounds the
   increment. The original masses may depend on the period.
2. [`common_final`](Massless.lean) proves for every positive cap
   $c_N$ that `LatticeGap.FinalMassless ↔ CommonFinal cap`.
   Here the **mass** itself lies in $(0,c_N)$ and is independent
   of the period. `CommonFinal` includes comparison with the
   programme's own zero-mass fields. We do not infer a
   massless limit from an arbitrary positive trajectory.
3. [`both`](AllLabels.lean) needs **no limit witness**.
   Take a trajectory and any two renormalizations on its
   zero-mass version, one plain and one ordered. Choose $c_N>0$.
   For some common $0<m_N<c_N$, with both coefficient maps
   kept, `EveryLabel` holds. This includes the actual
   `MassComparison` and `MassComparisonO` with all labels,
   both with zero scalar and with each lattice's own one-point
   subtraction. The more general result [`band`](Band.lean)
   covers prescribed locally bounded subtractions. It yields
   an interval of admissible choices, described [below](#quantifiers).

The action, measure, spin data and order at each lattice are
those of the
[statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/00f2eb909b764a3efa70bda2b52fd41dfe5d26d7/n1/research/lattice_gap_statement_20261229/LatticeGap)
and [ordered graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/00f2eb909b764a3efa70bda2b52fd41dfe5d26d7/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered).
The proofs change the mass in the measure and in each Berezin
reading. No bound on an inverse Dirac operator enters.

## Quantifiers

Let $i$ number periods, $N$ cutoffs. Write $A$ for a finite
set of labels, $k$ for a word length bound and $M$ for a test
bound. There is an order $r(A)$ such that, for each $A,k,M$
and **all sufficiently large $N$**, simultaneously for $i\le N$,

$$
  \left|F_{iN}(w)-H_{iN}(w)\right|\le\frac1{N+1}.
$$

Here $w$ ranges over all words of length at most $k$, with
labels in $A$ and test seminorms $p_{0j}\le M$ for
$j\le r(A)$. There is no support, separation or ordering
condition on the **tests** in this estimate. The order of
multiplication inside $w$ is retained. See
[`Uniform`](Uniform.lean) and the [graph maps](Leaves.lean).
The range $i\le N$ is enough for the iterated limits, including
every strict subselection. It gives no assertion at fixed $N$
for all $i$.

For prescribed scalars, assume [`LocalScalar`](Offsets.lean)
on each side. At each single lattice the scalar is bounded
on the panels used in the [finite calculation](proof.md).
The bound can depend arbitrarily on the lattice and the
panel. Also take a condition $A_N(m)$ holding on some
neighbourhood of zero for each $N$. [`band`](Band.lean)
provides $0<r_N<c_N$ such that **every** family in
$0\le m_{iN}\le r_N$ satisfies $A_N(m_{iN})$ and

$$
 \lim_{N\to\infty}\frac{m_{iN}}{a_N}\,\beta_{iN}^{\,j}=0
 \qquad (i,j\ \text{fixed}).
$$

The same choice handles keeping each scalar fixed, adjusting
it by the corresponding one-point difference and computing
the true centred functions. [`positive`](Band.lean) takes
the upper endpoint. It keeps both renormalization maps, both
scalar functions, the sets of labels, reflections and length
parameters. The proof supplies no lower rate for $r_N$.

## Use in the construction

[`new_leaves`](Bundle.lean) takes the five displayed
zero-mass hypotheses `Five`. It supplies the six ordered
leaves for the rebuilt programme. The sixth is the mass
comparison. To pass to plain fields [`joined`](Together.lean)
takes also $a_0>0$, `OneMap.Renorm` at the origin and the
zero-mass contact comparison. Its conclusion includes the
two sets of leaves, `Xi.MassZero`, preservation of the
twisted-pair and flux propositions in both directions, and
the positive field identification under its naming hypothesis.
See [the exact transport](transport.md).

No existence of a continuum theory, new score or positive
lower bound for the magnetic pair follows here. In particular
this does not prove the [coefficient bounds](../estimates.md)
at the mass specified in [#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628).
That mass is fixed before one knows the radii used above.
