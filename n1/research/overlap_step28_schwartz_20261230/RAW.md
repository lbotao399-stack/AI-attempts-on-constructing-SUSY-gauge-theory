# What must be estimated before the regulator limit

The construction implication in [RawConstruction.lean](ChargeLimit/RawConstruction.lean)
uses the article's signed correlations. Fix a countable dense test family `B`,
a nonempty ordered patch `P k` for every order (including zero), and one
triple $(z,y,w)$ with $w\ne 0$. Such test families and patches exist by
[`test_family_exists`](ChargeLimit/Countable.lean) and
[`patches_exist`](ChargeLimit/DecodedLaw.lean). The triple is unknown.

For a canonical scheme `L`, `RawTests.extract` proves

$$
  \mathrm{RawTests}(B,P,L,z,y,w)\ \land\ \mathrm{LatticeShort}(L)
  \ \Longrightarrow\
  \exists\,\sigma\text{ strictly increasing},\
  \mathrm{ChargedLaw}(L\circ\sigma,z,y,w,\mathrm{Interacting}).
$$

`RawTests.construct` concludes `Paper.SuperYangMills`. The extracted law has
essentially bounded individual word moments, Wightman theories, interaction
and the same charge coefficients in all sectors. Canonical means
`shrink L = L`, automatic for [the reduced arrays](ASSEMBLY.md).
The proof extracts one subsequence for all orders. There is no Cauchy
hypothesis in this implication.

The stronger conclusion on the **original sequence**, without the interaction
clause, has an exact criterion. By `raw_iff` it holds precisely when `RawTests`
holds, the [sparse patch sequences](RECONSTRUCTION.md) are Cauchy, and the
signed denominator is eventually nonzero. In the construction implication,
compactness gives convergence along the subsequence and the short-distance
pair supplies normalization there.

## The estimates in RawTests

* The original scaling and parity clauses and the [two families of bounds](RECONSTRUCTION.md)
  in `CountedBounds` give compactness and the spectral envelope.
* `CountedReflection` requires asymptotic positivity, including a vanishing
  imaginary part, for a fixed countable set of OS Gram readings.
* `RawCharts` compares [rotated Euclidean configurations](ROTATIONS.md).
  The admissible angular interval may depend on the order.
* `FiniteRows` bounds the adjoint rows after projection onto the **whole**
  space of translation invariants. The witness and the uniform constants
  have different quantifiers, given below.
* `RawWard` requires vanishing absolute [clock and Ward errors](WARD.md)
  for the same triple. It retains all polynomial kets from a dense alphabet.

`LatticeShort` separately asks for the normalized two-point comparison and
a one-sided reflected four-point comparison in [LatticeComparison.lean](ChargeLimit/LatticeComparison.lean).
The distance and scale limits are taken in their specified order.

All of these are hypotheses about the action. The reduction supplies
neither their estimates nor a triple realizing them. The choice of dense
sets, distributional approximation coefficients and seminorm costs uses
classical analysis. The word “finite” here concerns how many signed
correlations enter one reading. No effectiveness, complexity bound or
uniform stability under statistical error is claimed.

## Quantifiers of a finite reading

Write $D_n$ for the finite signed table and $e_r=1/(r+2)$. In
[FiniteReadout.lean](ChargeLimit/FiniteReadout.lean) the predicate
`Ceiling L F c` is

$$
  \forall t_0\ \exists t\ge t_0\ \exists n_0\ \forall n\ge n_0,\qquad
  F(D_n,t)\le c.
$$

The resolution $t$ is held fixed as the regulator index $n$ increases.
A cofinal subsequence preserves the inequality. If the inner limit exists
for all sufficiently large $t$, and the outer limit is $x$, this implies
$x\le c$. Conversely $x<c$ implies `Ceiling`. In particular the ceilings
$e_r$ for every $r$ are equivalent to a zero limit for a nonnegative error.

For rotations, $t$ sets the width of the Euclidean mollifier. For projected
rows and Ward equations, replace every word moment by `approximate P D_n t`,
a finite linear combination of patch readings. The coefficients are fixed
independently of $n$ and of the data. Under `Sampled` these functions of
words converge in the product topology in the indicated order. Continuity
of the finite Gram and clock expressions then gives the required limits.
[RawWard.lean](ChargeLimit/RawWard.lean) and [FiniteRows.lean](ChargeLimit/FiniteRows.lean)
prove both directions. No diagonal $t=t(n)$ is presumed valid.

## Testing the invariant projection

Write $Q_m(v)$ for the real Gram square of a formal sum, $E$ for evaluation
on the cyclic vector and $\Pi$ for the translation-invariant projection.
Let $S_{nj}$ be the [finite translation average](ChargeLimit/Sweep.lean) at
radius index $n$ and quadrature index $j$. Its weights sum to one.
For local moments the following statements hold.

$$
  \|\Pi Ev\|^2 \le Q_m(S_{nj}v),\qquad
  \lim_n\lim_j Q_m(S_{nj}v)=\|\Pi Ev\|^2.
$$

For the lower bound $v-S_{nj}v$ is a translation difference sum.
For equality, normalized averages fix invariant vectors, converge to zero
on translation differences and are uniformly bounded. Approximation of
$Ev-\Pi Ev$ by differences gives strong convergence, with no rate and
no simplicity assumption on $\Pi$. This proves
[`LocalMoments.sweep_iff`](ChargeLimit/SweepProjection.lean). Thus a
bound on the projected square only needs one finite pair $(n,j)$ per
precision and input.

For each ordered label list $\ell$, choose nonnegative integers $M,d$
**before** the test letters, ket and tolerance. For every tuple $f$ from
`B.letters`, every trial sum $v$, and every $r$, require some $n,j$ such
that the following expression, evaluated with the finite approximants to
$m$, satisfies `Ceiling` with threshold $e_r$.

$$
 Q_m(S_{nj}\,\mathrm{back}(\ell,f)v)
 - \left(M\prod_i \mathrm{sn}_d(f_i)\right)^2 Q_m(v).
$$

Here `back` applies the formal adjoint and `sn` is the finite supremum
of Schwartz seminorms. [SmallVacuum.lean](ChargeLimit/SmallVacuum.lean)
proves an equivalence with the pointwise `VacuumBounds` once local moments
exist. Two points are important for necessity and sufficiency.

1. The pointwise bounds yield bounded operators out of the invariant
   subspace. Their operator norms obey the displayed uniform estimate by
   [separate continuity and the product bound](ChargeLimit/RowCalibration.lean).
   This proves the existence of $M,d$ in that order.
2. Trial sums use finite subsets of coded words and a dense sequence of
   complex coefficient vectors on each subset. To extend the inequality
   in $v$, take the closure of the span of the pairs
   $(Ev,\Pi\,\mathrm{back}(\ell,f)Ev)$, interpreting the second component
   on the word domain. [TrialSums.lean](ChargeLimit/TrialSums.lean) and
   [TrialRows.lean](ChargeLimit/TrialRows.lean) use continuity of each
   word slot in this pair. Mere density of $Ev$ in Hilbert norm would
   leave a gap for an unbounded adjoint. The extension in $f$ uses
   separate continuity of the adjoint on each fixed domain vector.

## Why the reflection list suffices

[ObservationCodes.lean](ChargeLimit/ObservationCodes.lean) encodes finite
linear combinations of local ordered readings in a second countable space.
Different orders and label lists are allowed in the same code. For a given
class of functionals take a countable dense subset of its preimage in that
space, then map back. Every selected functional belongs to the original
class. [SmallReflection.lean](ChargeLimit/SmallReflection.lean) applies
this to the full Gram forms with complex coefficients. Positivity extends by
closedness at the limiting table, where continuity follows from convergence
on ordered tests. This keeps all cross terms, including the empty word.
