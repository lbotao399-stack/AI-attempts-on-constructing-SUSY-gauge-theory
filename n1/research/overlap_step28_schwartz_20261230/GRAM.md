# Construction on finite Euclidean word sums

[Guide](README.md) · [Spectral criterion](STEPS.md) · [Pauli criterion](TANGENT.md) ·
[Scalar sharp-time forms](SHARP.md) · [Word vectors](VECTORS.md)

## What is proved

[`Heat.words_iff`](ChargeLimit/WordEvolution.lean) characterizes which scalar
Gram and shift data have a dense Hilbert realization with nondegenerate
holomorphic heat flow. [`Heat.GramChecks.construct`](ChargeLimit/WordTests.lean)
uses that realization to reach `Paper.SuperYangMills`. The latter is an
implication with five additional checks on the regulators and readings.
The input `WordInput` contains no Hilbert space, field operator, generator,
unitary representation, spectral measure or analytic continuation.

## Scalar data and conventions

Let $D$ be the complex vector space of finite sums of positive-time words.
It may for instance be a free space on labels with their spacetime profiles.
All tests below concern arbitrary finite sums, with no topology required on
$D$. Give a Hermitian positive semidefinite form $G$ and put
$n(x)=\sqrt{\operatorname{Re} G(x,x)}$. The intended value on two words is
the separated Euclidean reading with the first word reflected and adjointed.
Let $S(t,a)$ be a representative shift by positive Euclidean time $t$ and
spatial displacement $a$. These functions need only obey the following
[relations in Gram entries](ChargeLimit/WordShifts.lean).

* $G(x,S(t,a)y)=G(S(t,-a)x,y)$.
* $G(x,S(s+t,a+b)y)=G(x,S(s,a)S(t,b)y)$ for $s,t>0$.
* For each $x$ and every $c>0$, a finite $M$ bounds
  $n(S(t,0)x)\le M e^{ct}$ for all $t>0$. A uniform bound for each fixed
  $x$ suffices as well.
* $\operatorname{Re}G(x,S(t,0)x)\to\operatorname{Re}G(x,x)$ as $t\downarrow0$.
* $n(S(t,a)x-S(t,0)x)\le n(x-S(t,0)x)$ whenever $|a|\le t$.

The last comparison is the spectral test. It only uses two norms computed
from finite Gram entries. It is distinct from reflection positivity.
Linearity of the representatives and literal equality of representatives
under composition are unnecessary.

## The extension

Take the [separated completion](ChargeLimit/WordGram.lean), writing $j$ for
the dense map. For $f(t)=n(S(t,0)x)$, reflection and Cauchy–Schwarz give
$f(t)^2\le n(x)f(2t)$. The [doubling argument](ChargeLimit/MomentDoubling.lean)
bounds $e^{-ct}f(t)$ by $n(x)$. Indeed its finite supremum $M_c$ satisfies
$M_c^2\le n(x)M_c$. Letting $c$ tend to zero proves contraction. Spatially
displaced vectors have the same norm by reflection.

The adjoint relation tested against $jD$ implies linearity of
$x\mapsto jS(t,a)x$. The contraction bound removes the radical. The resulting
[operators](ChargeLimit/WordStep.lean) satisfy both the exact semigroup law
and the adjoint law on the completion. Strong return follows from
\[
 \|jx-jS(t,0)x\|^2 \le
 2\bigl(\operatorname{Re}G(x,x)-\operatorname{Re}G(x,S(t,0)x)\bigr).
\]
[`ShiftLaw.recovery`](ChargeLimit/WordReturn.lean) extends this from a dense
range to every vector. The difference test transfers in both directions by
continuity. The [Euclidean extension theorem](ChargeLimit/StepCriterion.lean)
now produces the entire tube action. Conversely, restricting such an action
to a compatible dense word realization gives all the scalar conditions.

Two real numbers fix the endpoint. For a proposed empty word $o$, require
$\operatorname{Re}G(o,o)=\operatorname{Re}G(o,S(1,0)o)=1$.
[`Evolution.vacuum_iff`](ChargeLimit/WordEndpoint.lean) proves that this is
equivalent to $jo$ being a unit vector in the fixed subspace. There is no
assumption of vacuum uniqueness.

## From the scalar matrix to the target

Add the [sharp-time insertion matrices](SHARP.md) with scalar reflection.
`WordInput.rows` and `WordInput.endpoint` are now constructed constants.
[`GramChecks`](ChargeLimit/WordTests.lean) asks for the following facts.

1. The physical sequence is in the canonical coordinates.
2. The [sampled signed products](PACKETS.md) agree with these heat readings,
   including the common seminorm bounds required for sampling.
3. Interior chart equalities hold for the constructed heat kernels.
4. The regulated [Ward limits](ChargeLimit/HeatWard.lean) hold with one
   common fit and a nonzero normalization.
5. The signed lattice [short-distance comparisons](ChargeLimit/LatticeShort.lean) hold.

These imply both a bounded interacting charged sector law and the exact
article target. This reduction leaves the physical estimates and the
identification with the actual signed measure to prove. It does not turn
reflection positivity of an auxiliary positive ensemble into a statement
about the signed Pfaffian.

## Transfer from a generating lower family

Let $j_0:D_0\to D$ compare the two systems of finite sums.
[§Generation§](ChargeLimit/LowerWords.lean) tests equality of the Gram
entries and approximation of every new word sum by an image in the new Gram
seminorm. Compatibility asks for the shift defect to have seminorm zero.
No inverse map on representatives is needed.

With the new positive Gram law and reflected shift hypotheses,
[§Generation.test_iff§ and §words_iff§](ChargeLimit/LowerTest.lean) transfer
the spectral comparison in either direction. In particular a proof of it
on a generating lower family suffices. The [canonical
unitary](ChargeLimit/WordUnitary.lean) determined by the Gram map intertwines
[the whole tube and the invariant spaces](ChargeLimit/LowerTransport.lean).
This proves spectral transfer before any argument using rotations.

For the common labels, equality of scalar compact entries on lower words
is [equivalent to intertwining the insertion
operators](ChargeLimit/LowerInsertion.lean). Norm limits give the same fact
for the point rows. If the empty words agree modulo the radical, all
[ordered kernels](ChargeLimit/LowerKernel.lean) agree, including order zero.
[§WordMap.checks§](ChargeLimit/LowerChecks.lean) transfers all five checks
for the same regulators, tests and fit. The lower-family comparison and
generation are hypotheses here, separate from equality of a few two-point
functions.
