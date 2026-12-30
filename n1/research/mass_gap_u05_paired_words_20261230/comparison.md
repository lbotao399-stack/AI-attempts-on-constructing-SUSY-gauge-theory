# Three ways to use the finite theorem

All limits below refer to the same original all-antiperiodic
regulator. The cutoff tends to infinity at fixed physical period.
The predicate then requires the result for every sufficiently large
period. The four choices of reflection plane use the same notes $D$.
The comparison coupling, heat time and signed mass are auxiliary
parameters. See the [reflection schedule, especially (1) and §§4–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md).

## Comparing the same polynomials

Fix a finite list of strict words. Write $P_{xy,N}$ for the
[packet](Deletion.lean) of marks after reflection, reversal and
a common shift $\Delta_N=-a_N e_\mu/2$.
[`original_entry`](CommonInsertion.lean) and
[`heat_experiment`](WordHeat.lean) identify the two numerators

$$
 A_{xy,N} = \int w_{\beta_N}(U)
               \mathcal B_{U,0}(P_{xy,N}(U))\,dU,\qquad
 H_{xy,N} = \int w_{\beta}(U)
      \langle\Omega|P_{xy,N}(U)(F)
        e^{mB} e^{u Q(H_W(U))}\mathcal P\rangle\,dU .
$$

Here $F$ is the full field of [the finite calculation](plane.md).
The second integral includes the exact gauge density and is a
positive semidefinite matrix under the coefficient laws.
Let $Z_N$ denote the [original denominator](Original.lean) with
no insertions. It is strictly positive by the finite measure theorem.

[`HeatApproximation`](HeatApproximation.lean) asks for the following.

1. There is a finite $B_0\ge0$ with $|A_{xx,N}|\le B_0 |Z_N|$
   for all $x$ and all sufficiently large $N$.
2. Given any $\epsilon>0$, for all sufficiently large $N$ one can
   choose **one** $\beta,u\ge0$, $m\in\mathbb R$ and $c>0$ such that
   $\max_{x,y}|A_{xy,N}-cH_{xy,N}|\le\epsilon |Z_N|$.
   Equivalently use a bound on every entry, which also covers an
   empty list. The absolute value is taken after integration.

The second condition allows a common positive normalization, with
no freedom to fit the entries separately. The choice
$\epsilon=1/(t+1)$ bounds $|cH_{xx,N}|$ by $(B_0+1)|Z_N|$.
This gives [`Comparison`](Comparison.lean). It is a sufficient test.
There is no expectation here that the prescribed renormalization
coefficients must agree for the two different histories of the
paper. The second method below allows them to differ.

## Returning to the coordinate plane

[`Plane.gram`](Normalized.lean) uses the full physical denominator.
The auxiliary diagonal bound controls its off-diagonal entries by
positivity. Taking a two-word list gives a bound for each shifted
strict pair. The subtlety is that a bound with a cutoff threshold
depending on the tests cannot simply be applied to moving tests.

[`return_pair`](Return.lean) uses the smaller support margins
of [nearby pairs](NearPair.lean). The original pair bounds apply
for each fixed tuple in that neighborhood. The ordered readings,
as functions of the shifted test arguments, are separately
multilinear and continuous with the scalar continuity hypothesis.
The Baire argument on the fixed support subspaces gives control
along the shrinking translations. The difference between shifted
and unshifted entries tends to zero. This does not require convergence
of the entire cutoff sequence of correlation functions.

There is one cutoff threshold for the finitely many entry errors.
If their maximum is $\epsilon$, the error on a quadratic form with
coefficients $b$ is at most
$\epsilon(\sum_j|b_j|)^2$. [`AtPeriod.forms`](Reflection.lean)
therefore also allows moving coefficients of bounded total absolute
value. [`NumberData.transfer`](MeanCriterion.lean) gives the original
leaf from `Conventions`, `NumberData` and the two estimates above
for the specified families of words.

## Two retained levels

A second sufficient condition [`HistoryBounds`](ReflectionTarget.lean)
allows a different supported experiment at each retained level.
Here are the constants and the required identifications. They are
hypotheses about the actual integrals.

* The [first representation](StartPair.lean) uses the same
  probability law and ket for $A/Z_N$ and a retained numerator
  divided by $Z_N$. Each entry is an integral of a sum of ordered
  products of at most $d$ marked operators against the corresponding
  rows. In the notation there the sum of row norms, each operator
  norm and the ket norm are bounded by $B\ge1$. Operator differences
  cost $B Q_t^{-1/20}$. The parameters $d,B$ are independent of
  $t,N$, and $Q_t$ tends to infinity. The resulting error is at most
  $B(d B^d B)Q_t^{-1/20}$.
* The [second representation](LevelData.lean) uses a positive
  compensation $c_0$ on the retained numerator and on one scaled
  paired numerator. A level constant $M\ge1$ may depend on $t$.
  Require $1\le M c_0 |Z_N|$. Arrays include the entire insertion
  on each paired entry. The two histories have a common reference
  measure, explicit law densities, and the measurability conditions
  in the structure. [`Feedback`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u05_twisted_vacuum_20261230/Feedback.lean#L13-L22)
  is needed for the errors $e_{j,N}$ of these histories.
* The normalized link noise at a predictor $V$ has a one-link
  price $1-\operatorname{Re}\operatorname{Tr}(UV^{-1})/2\in[0,2]$.
  [`noise_variation`](NoiseKernel.lean) proves the **full** $L^1$
  distance bound $8\kappa |\Lambda|\,|\beta-\gamma|$ for four
  links per site and $\kappa\ge0$. It includes the change of
  the one-link normalizer. [`GaugePath.cost`](GaugePath.lean)
  adds the likelihood costs for the same predictor functions
  evaluated on each history. To apply the estimate each cost must
  be bounded by $p_j e_{j+1,N}$, with $\sum_{j<t}p_j\le M$.
* The [ket estimate](Exhaustion.lean) allows norm limits of an
  exponential times an ordered sum of products on supports.
  [`Charge`](Charge.lean) charges the change of an operator to the
  difference between two scalar budgets. In particular
  [`unmarked_bound`](Gas.lean) keeps the full exponential, and
  [`packing`](Packing.lean) allows a separate multiplication order
  on each support. Contractive substitutions, common insertions
  and the bra bounds in `LevelData` are still required.

[`FixedEstimates.transfer`](FixedEstimates.lean) yields the
[retained result](Retained.lean) with constant $L=M^2$.
In units of $|Z_N|$ the combined entry error is at most

$$
 B(d B^d B)Q_t^{-1/20}
       + (L+2)L^2 L\cdot4\,2^{-(N-t)} .
$$

First choose $t$ for the first error. With this $t$ fixed take
$N$ large for the second. The proof uses no uniform bound on $M$
as $t$ grows. [`analytic_reflection`](ReflectionTarget.lean) then
uses the coordinate-plane argument above. Applying it to the
interacting theory needs the actual expansions with their common
normalizations and the stated bounds for all the prescribed words.

## Changing the scalar

The third use is a transfer from a scalar that reflects correctly
on the comparison grid to a different scalar. [`recentered_reflection`](GridReflection.lean)
handles the exact one-point mean by expanding over ordered deletions
and passing to the limit on the corresponding finite collection.
The resulting assertion refers to `exactNotes D`.

[`OddGrid.reflection`](OddGrid.lean) instead starts with a periodic
table of derivative coefficients and ends with its average. Suppose
$a_0=(2r_N+1)a_N$ eventually and the table has the
[reflection law](GridTable.lean) about $-a_0/2$ and the required
period. Translating its lattice argument by $-r_N e_{\mu-1}$
puts the plane at the half-spacing cut. The average is unchanged.
At a boundary, an unrestricted cell of translates may leave the
test box. [`split_half`](Inward.lean) uses inward choices for the
four axes when $8 a_0$ is smaller than the period. Averaging the
residues separately on those pieces [bounds the change of scalar](Averaging.lean).
This argument needs comparison estimates for the original aligned
tables. It does not prove their periodicity, reflection law or
the interacting renormalization estimates.
