# From changing slabs to a single field

## Power tests, cube sums and the order of approximation

Fix a Gram realization $E$ of the words and denote the image of a formal
combination $x$ by $q(x)$. The [board criterion](VryConverse.lean) is
equivalent to reflection of the two maps $A,D$, a nonnegative budget $R$
and $\|q(Ax)\|\le R\|q(x)\|$ for every finite combination. For the reverse
implication, reflection bounds $D$ on the same span. Iterate the bounds
on $DA$ and test against a single word. This also works at $R=0$.
Consequently [finite cube sums](VryCubes.lean) can use the sum of their
budgets. The cubes may use different power-test constants.

At fixed label, spatial test and dyadic width let $a_r,b_r$ be the two
sequences of layer pairs. [Weak](VryClaim.lean) only tests the forward
map on a pair of atoms. [Linearity](VrySpan.lean) gives Cauchy sequences on
each fixed pair of finite sums. If $q(x_r)$ and $q(y_r)$ converge, first
fix an index $k$ and bound the error from freezing both vectors by

$$
R\|q(x_r)-q(x_k)\|\,\|q(y_r)\|
+R\|q(x_k)\|\,\|q(y_r)-q(y_k)\|.
$$

Here the operator is still $A_r$ in **both** terms of the comparison.
[MovingSlabs.changing](VryChanging.lean) chooses $k$ so the limiting
error is small, then uses the Cauchy test at that fixed pair.
This avoids a convergence rate depending on the heat-difference step.
[Convergence of the jets](VrySeq.lean) applies to the actual coupled
sequence. [The transfer](VryEnd.lean) gives a contact bound with exponent
$k+j_0+3$ from the two powers $k+j_0+1$ and $k$ at each width.
[Constant sequences](VryFixed.lean) recover the previous hypothesis.

## Where the word tests come from

* [Frame](ToVFClaim.lean) gives a finite expansion of each label with
  scale and reflection rules. [Compact profiles](ToVFExact.lean) give an
  even time pulse and a spatial cutoff which eventually acts identically
  on each fixed compact test. The quantifier is per test.
  [The frame theorem](ToVFEnd.lean) verifies the geometric probe laws.
* [GradedDensity](ToVLClaim.lean) uses one label-linear density on each
  closed time band between the two words. Its mark contains the scale
  and the reflection phase. [Slicing](ToVKSlice.lean) in
  [Lebesgue coordinates](ToVKSpace.lean) gives the interior insertion
  law. [The source theorem](ToVLEnd.lean) also proves asymptotic
  linearity of the encoded contact readings.
* [SchwingerRead](FdChartClaim.lean) uses two copies of a common label
  list. Within each copy the tests have pairwise disjoint compact
  supports in positive time. The kernel is continuous on configurations
  with distinct points in each half. [Restoring the phase](FdChartPhase.lean)
  gives the reflected pairing. [Chart coverage](FdChartEnd.lean) then
  supplies the point-vector condition used in the
  [local density proof](../overlap_local_cyclicity_20261230/CYCLIC.md).
  No value on the coincident-point diagonals is requested.

[The final theorem](NtvEnd.lean) uses all three tests for the same word
model. The spatial matrix coefficients first determine the sharp-time
form, then the real-time smeared field. Local polynomial totality refers
to that field. At order $k$ the resulting estimate uses input energy
order $k+2m$ and the test mass at order $k+m$, with a factor $2^{k+m}C$.
