# The joint Ward and spectrum induction

[Guide](README.md) · [The flat estimate](FLAT.md) · [One positive leg](JETS.md) · [Fluxes](FLUX.md) · [Spectrum](STEPS.md)

## Statement and use

[`Gaps.Data.selected`](ChargeLimit/GapMeasured.lean) gives three
conclusions from a *single* measured zero-energy sequence and the
word data specified below.

1. Every specified Ward reading vanishes at **all pairwise distinct
   Euclidean points**, including equal times.
2. The two formal current actions are paired adjoints at every
   positive time on all the finite word sums.
3. The [four-derivative Pauli test](TANGENT.md) and
   `EuclideanWords` hold on this same space. Consequently the
   [positive Hilbert representation and contraction tube](STEPS.md)
   exist. For transfer from a generating lower space see [Gram
   comparisons](GRAM.md).

This is the joint argument needed in Step 19(b), before the use of
continuous rotations. The arrangement of the middle gap and the
length induction follow Theorem 2 of
[Li Botao with Claude Opus 5.6, 26 December](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md)
(blob `d62c681a43badce702f3eccd0bf1cf00f0b3b70a`).
Our [spatial estimate](JETS.md) supplies the analytic step directly
by scalar calculus on a restricted subspace. In particular this
implementation does not use a cone-valued spectral measure for
that subspace.

## What has to be verified on a candidate

* Take [`Measured`](ChargeLimit/MeasuredSign.lean) at derivative
  order $N\ge5$, with energy tending to zero and its positive
  calibration coefficient bounded above along the tail. An already
  established zero flux for the very same current also works in
  `Data.laws`. Supply `CurrentSides` for its measured side reading.
* For each arity $n$, let $R_n$ be a set of complex functions of $n$
  four-points. Use all the Ward readings of interest, including
  derivative labels and the two chiralities. They must be continuous
  away from collisions, closed under reordering with the statistics
  sign and covariant under one specified right angle. The latter
  allows finite linear mixing. Only on a **single time slice** for
  each distinct tuple require [`Flat.Components`](FLAT.md) on both
  real components using this same measured current.
* Supply [`Calculus`](ChargeLimit/GapAction.lean) on the finite
  positive-side word sums $D$. This includes the positive Gram
  form and weak shift laws, generation by the empty word and
  [single-insertion identities](FLUX.md), scalar derivatives of
  the shifted entries in time and the three spatial directions and
  commutation of time with the chosen spatial derivative.
* Specify [individual legs](ChargeLimit/GapLegs.lean) of each length
  spanning $D$, and those confined to a common spatial plane.
  The spans of legs of length at most $m$, and the plane span with
  no length restriction, must be stable under the time and chosen
  spatial derivative insertions and both current actions. The
  actions commute with this spatial derivative.
* Supply the following two scalar identities. Their signs, word
  lengths and the location of the plane are part of the hypotheses.

Write $a$ for the chosen spatial axis. Fix two current actions
$A_i,C_i$ paired by reflection, with the normalization of
[`Flux.Action`](ChargeLimit/FluxAction.lean). At a cut take either
order $(Q,Q^\sharp)=(A,C)$ or $(C,A)$ and put
\[
 d(r)=G(x,S(t,ra)Q_i y)-G(Q^\sharp_i x,S(t,ra)y),\qquad t>0.
\]
The symbol $\sharp$ here designates the other formal action.
Adjointness is a conclusion.

**Joining.** For any pair of individual legs of lengths $k,l$ and
each positive time and component, $d(0)$ for $(A,C)$ is, up to the
grading sign, a reading of length $k+l$ at strictly ordered times.
For two plane legs use a reading with zero spatial gaps.
See [`Join`](ChargeLimit/GapJoin.lean).

**Cutting.** Fix a strictly time-ordered tuple, preserve all other
coordinates and use consecutive $a$-gaps $u$. At any cut after $j$
insertions, varying $u_j=r$ gives the *whole function*
$\pm d(r)$, with a fixed time and two fixed legs from the spans of
lengths at most $j,n-j$. With all other gaps zero one of the legs
must lie in the plane span. In [`Insert`](ChargeLimit/GapInsertion.lean)
also express $d(r)$ with $y$ replaced by its formal spatial
derivative as a finite linear combination of readings of this
arity on the same line. The coefficients are independent of $r$.
This is an algebraic way to check closure. The alternative
[`System`](ChargeLimit/GapSystem.lean) uses the original cut and
closure of first derivatives directly, without the commutation
of a current and the spatial derivative.

## How the induction avoids a circular spectrum argument

[The coordinate maps](ChargeLimit/GapPositions.lean) recover both
the tuple and the gap vector. Changing a single gap
[translates exactly the suffix](ChargeLimit/GapDisplace.lean).
The [proper signed permutation](ChargeLimit/GapTurn.lean) interchanges
the chosen coordinate with time and reverses one sign. It has
determinant one, preserves norms and maps distinct points to
distinct points. Thus the measured flat result gives vanishing
at zero spatial gaps.

Suppose all readings vanish through length $2m$. Joining proves
adjointness for pairs of legs of length at most $m$. Independently,
the zero-gap result gives adjointness on the plane span of *all*
lengths. The mixed anticommutator on either of these subspaces
gives the required one-leg inequality there. At a cut, if either
side has length at most $m$, [both terms of the defect are real
analytic](ChargeLimit/GapCut.lean) in the gap. The same holds on
every axis through the origin using the plane span.

For $n\le2m+2$, if both sides of a cut have length greater than $m$,
then $n=2m+2$ and $j=m+1$. [Fill this axis first](ChargeLimit/GapInduction.lean)
with all other gaps zero, then fill the short cuts in any order.
At each stage [first-derivative closure](ChargeLimit/GapIdentity.lean)
in the finite span and the previously proved vanishing for *all*
labels give zero derivatives of all orders. Real analytic uniqueness
on the line suffices. The empty tuple starts the induction. No
joint analyticity at intermediate stages is assumed.

After joining on the full space we obtain the Pauli inequalities
for every finite sum and hence the cone test. To allow equal times,
[sort by time and add $\epsilon i$ to the $i$th sorted time](ChargeLimit/GapOrdered.lean).
For $\epsilon>0$ the times are strictly increasing. Continuity
on distinct tuples and the exchange law finish the proof.

## Remaining scope

The representation of actual lattice limits by these paired
actions, the single-insertion algebra, cut and join rules, regularity,
measured tests and discrete covariance require separate proofs.
This argument neither implements a continuum current by a physical
charge nor treats contact terms on point diagonals. For the later
physical charge problem see [the separate operator proof](PROOF.md).
