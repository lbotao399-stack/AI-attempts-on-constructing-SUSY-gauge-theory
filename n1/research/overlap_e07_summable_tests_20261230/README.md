# From one common test bound to a sum of independent suprema

[Task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · E07.2 · adjoint overlap.
Guo Shaoyang (human operator), OpenAI GPT-6.3 Astra (Codex, formalization and replay), 30 December 2026 Beijing.
Input **aed23f88c7f0416f28e05ae89ae2367fd273b93c**. The argument being
formalized is [Li Botao's supplement, §1, (1)–(2)](../overlap_e07_physical_scope_20261229/assignment-tests.md#L19).
The [original finite proof](../overlap_e07_physical_scope_20261229/AssignmentTests.lean)
and the E07.2 assessment are unchanged.

## Statement

Fix normed spaces $X,V$ over a normed field and a finite assignment
set $S$. Let $T_i:X\to V$ be linear with
$\sum_{i\in S}\|T_i x\|\le b\|x\|$ for every common test $x$.
Suppose each admissible test $f_u$ has an expansion with a specified
sum $f_u=\sum_j c_{uj}\psi_j$, $|c_{uj}|\le e_j$, $e_j\ge0$ and
$K=\sum_j e_j\|\psi_j\|<\infty$. Then

$$
\sum_{i\in S}\sup_u\|T_i f_u\| \le b K .
$$

The supremum is taken separately for each retained assignment.
The bound includes no factor depending on the cardinality of $S$.
With the same basis data, a varying finite $S_N$ and $b_N\to0$,
this sum tends to zero. The cutoff can run along any filter.
In this abstract step the expansion is supplied as **HasSum**. No
completeness assumption on the target space is needed.

## Correspondence

| Original step | Checked Lean statement | Scope |
| --- | --- | --- |
| Common set of modes and coefficient bounds, [§1](../overlap_e07_physical_scope_20261229/assignment-tests.md#L43) | [assigned_sup](SummableTests.lean) | Bounds each image by the sum of its own norm majorant. Interchanges only a finite assignment sum with a summable series. Allows coefficients depending on both indices. |
| Apply the common estimate to one mode at a time, [finite inequality](../overlap_e07_physical_scope_20261229/assignment-tests.md#L61) | [common_to_assigned](SummableTests.lean) | Continuous linear maps preserve each supplied expansion. The summable norm envelope is shared by the family. |
| Continuity from (1), [passage to (2)](../overlap_e07_physical_scope_20261229/assignment-tests.md#L68) | [linear_to_assigned](AssignmentLimit.lean) | Derives continuity on the retained list from (1). Extending the restricted family by zero removes any condition outside it. |
| Cutoff-dependent lists, [§2](../overlap_e07_physical_scope_20261229/assignment-tests.md#L86) | [assigned_limit](AssignmentLimit.lean) | Squeezes the sum of the separate suprema between zero and $b_N K$. This needs a common finite cost $K$. |

There is a sharp reason to keep the envelope explicit. On $\ell^1_d$
the coordinate maps satisfy the common estimate with $b=1$.
Taking the unit ball as test family gives a sum of suprema equal to
$d$. The coordinate basis has $K=d$. The bound is attained, so a
dimension-free conclusion cannot follow from linearity and (1) alone.

## Counting Fourier modes and allowing output multipliers

This follow-up to [#1648](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1648)
starts from **f7e87af2b1f3c0a4ed036445057a0b8e738c2aa0**. The earlier
scope review covers its original head. Guo Shaoyang operated the
additional formalization with OpenAI GPT-6.3 Astra (Codex) on
30 December 2026 Beijing.

Write $r(v)=\max_i |v_i|$ for $v\in\mathbb Z^p$, with $r=0$ on the
empty tuple. The original [Fourier argument](../overlap_e07_physical_scope_20261229/assignment-tests.md#L43)
uses $h+p+2$ derivatives to give the coefficient estimate. At the
summation step, decay of order **$h+p+1$** already suffices.

* [**dyadic_cost**](DyadicWeights.lean) proves absolute summability
  and the explicit upper bound
  $\sum_v(1+r(v))^{-p-1}\le 2\cdot4^p$.
  Put $k=\lfloor\log_2(1+r)\rfloor$. Shift every integer coordinate
  by $2\cdot2^k$ to inject the frequencies at level $k$ into a box
  with $(4\cdot2^k)^p$ points. The total cost of a level is at most
  $4^p2^{-k}$. The proof defines the injection, verifies a left inverse,
  sums the finite fibers and then sums the geometric series.
* [**test_cost**, **summable_tests**, **tests_total**](SharpTests.lean)
  use $\|\psi_v\|\le K(1+r)^h$ and
  $e_v=C/(1+r)^{h+p+1}$ to deduce
  $\sum_v e_v\|\psi_v\|\le 2CK4^p$.
  [**smooth_assignment** and **smooth_assignment_limit**](SharpTests.lean)
  give the bound $2bCK4^p$ for nonnegative constants and convergence
  for changing finite lists when $b_N\to0$. The coefficients must
  satisfy $|c_{uv}|\le e_v$ and the test expansion must have sum $f_u$.
* [**multiplier_assignment**](MultiplierTests.lean) handles the
  [retained-variable step](../overlap_e07_physical_scope_20261229/assignment-tests.md#L71).
  Suppose $\sum_{i\in S}\|\mu_{iv}\|\le b\|\psi_v\|$ for each mode.
  An operator $M_{iuv}$ on the output of this comparison may depend on
  the assignment, test and mode, with $\|M_{iuv}\|\le e_v$.
  For complete target space the theorem proves norm summability,
  convergence of the vector series and

  $
  \sum_{i\in S}\sup_u\Big\|\sum_v M_{iuv}\mu_{iv}\Big\|\le 2bCK4^p .
  $

  This variant requires no prespecified sum and no operation on a
  derivative of the multiplier. It assumes a nontrivially normed field.
  The constant is a uniform upper bound, with no optimality claim.

## From coordinate derivatives to the periodic estimate

The next step after [#1652](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1652)
uses **abb2ada654d849314c5832525421a34c9da5738a**. It addresses a single normalized
periodic box in the proof of [§1](../overlap_e07_physical_scope_20261229/assignment-tests.md#L43).

Write $m=h+p+1$. A jet $J$ gives one continuous complex function on
the unit $p$-torus for each ordered list of coordinates. Through order
$m$ each successor is the ordinary partial derivative along the given
translated coordinate line. Entries beyond $m$ play no role. Suppose
all entries of all test jets through order $m$ have sup norm at most $C$.
The norm on the space of tests is the maximum of the sup norms through
order $h$. The linear maps in (1) act on the span of realized order-$h$
arrays with this norm. Then **periodic_assignment** gives

$
  \sum_{i\in S}\sup_u \|T_i f_u\|
       \le b C (2\pi)^h (2\cdot 4^p).
$

Neither Fourier convergence nor a coefficient bound is an input to this
statement. The target need not be complete. The following table traces the
argument through the actual normed space.

| Part | Lean proof |
|---|---|
| [PeriodicModes](PeriodicModes.lean) and [TorusPartial](TorusPartial.lean) | Identify the mass-one measure and differentiate the translated Haar integral using a constant integrable majorant. **coefficient_partial** gives the multiplier $2\pi i v_j$, with the sign fixed by translation. |
| [JetDecay](JetDecay.lean) | In a largest coordinate take $m$ derivatives. For $r\ge1$ use $2\pi r\ge 1+r$. Handle the zero frequency by the integral estimate. **jet_envelope** gives the required decay already at order $h+p+1$. |
| [JetModes](JetModes.lean) | Realize the derivatives of the character and identify the coefficients of every entry. **window_growth** bounds its finite array norm by $(2\pi)^h(1+r)^h$. |
| [WindowSeries](WindowSeries.lean) | The dyadic estimate gives absolute convergence in the finite product norm. Apply uniqueness of the absolutely summable Fourier series to each derivative to prove **window_series**. |
| [PeriodicAssignment](PeriodicAssignment.lean) | Pass the series to the subspace containing both the modes and the given jet. This avoids extending a vector-valued map to arbitrary arrays. **periodic_assignment_limit** allows changing finite lists and yields convergence as $b_N\to0$. |

## Smooth tests in a fixed finite cover

On **c71cc37834fbd5d21cac8547e1f9204c8b18dc3b** we implement the cutoff and domain steps
of the [same proof](../overlap_e07_physical_scope_20261229/assignment-tests.md#L43).
These steps were also discussed in the
[Claude Opus 5.6 AI review of #1661](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1661#issuecomment-8195794409).
That review concerns the earlier version.

For each lift $j$ use a normalized unit torus, an allowed set $K_j$ and
a smooth cutoff $\chi_j$ vanishing off $K_j$. Here smooth means continuous
ordered coordinate derivatives of every order. The inputs $f_{ju}$ are
smooth, vanish off $K_j$ and have derivatives through $h+p+1$ bounded by
$C_j$. The cutoff equals one wherever such an input is nonzero.
Each $T_{ji}$ is linear on **smooth functions vanishing off $K_j$ only**.
Assume the common bound (1) with constant $b_j$ on that domain. Allow
arbitrary factors $|d_{jiu}|\le1$, including fixed spin signs. Then

$$
 \sum_{i\in S}\sup_u\left\|\sum_j d_{jiu} T_{ji}(f_{ju})\right\|
 \le \sum_j b_j 2^h\|\chi_j\|_{C^h} C_j (2\pi)^h (2\cdot4^p).
$$

There is no cost proportional to the number of assignments.

| Source step | Checked implementation |
|---|---|
| Smooth domain | [SmoothWindow](SmoothWindow.lean) and [SmoothSupport](SmoothSupport.lean) show that the series converges in the subspace spanned by smooth arrays and that every element of this subspace has a smooth representative. [SmoothDomain](SmoothDomain.lean) applies the common bound there. |
| Multiplication | [JetProduct](JetProduct.lean) splits each ordered derivative between the two factors. [SmoothSupport](SmoothSupport.lean) bounds the product by $2^h$ times the two window norms. |
| Larger box | [BoxTests](BoxTests.lean) maps the smooth window to a function on the allowed domain by multiplying its zeroth entry by the cutoff. **cutoff_recovers** uses the plateau pointwise. [CutoffEstimates](CutoffEstimates.lean) transfers (1) with the displayed loss. |
| Independent suprema | [FiniteGlue](FiniteGlue.lean) and [SignedGlue](SignedGlue.lean) control the finite sum using bounded ranges on each lift. [AtlasTransfer](AtlasTransfer.lean) and [SupportedAtlas](SupportedAtlas.lean) prove the displayed estimate. |
| Limit | [SupportedLimit](SupportedLimit.lean) allows varying assignments, maps, signs and test families. The finite cover, cutoffs and jet bounds are fixed. If every $b_j$ tends to zero, so does the left hand side. |

## Retaining a measurable variable

At **eec0a08a37de6edfbca0d5e28da539c31ce22388** we take the
[retained-variable paragraph](../overlap_e07_physical_scope_20261229/assignment-tests.md#L74)
on one fixed lift. The [review of #1668](ROOT_PR1668_SCOPE.md)
covers the earlier finite cover argument.

Let $\mu$ be a reference measure on the retained space $W$ and let $V$
be a complex Banach space. Assume the measured outputs after the
prescribed variations take values in $L^1(\mu;V)$. Use the common
summed estimate on supported smooth functions. For a test $J(x,w)$
the only measurability hypothesis is measurability in $w$ of the
values at each $x$. Take the same uniform derivative bounds in $x$.
For each assignment, apply the cutoff to each Fourier mode **before**
measurement. Multiply the resulting density by that mode's scalar
coefficient at $w$. The series converges absolutely in $L^1$. The
sum of independent suprema of total variation is bounded by the same
single-lift cost as for the supported smooth tests.

| Step | Declaration and scope |
|---|---|
| Measurability and multiplication | [borel_coefficient](BorelModes.lean) obtains joint measurability and integrates in the periodic variable. [densityAction](DensityAction.lean) acts on $L^1$ by the bounded coefficient, with its essential bound. |
| Total variation | [partition_bound](PartitionBound.lean) works for any finite disjoint measurable family. [simple_partition](SimplePartition.lean) attains the norm for simple densities using value fibers. Approximation in $L^1$ gives [variation_eq_norm](VariationNorm.lean). Families indexed by finitely many values of $V$ suffice for the supremum. |
| Summed bound | [borel_assignment](BorelAssignment.lean) uses the common bound on modes. [measured_lift](MeasuredLift.lean) applies it to the supported tests and converts the norm to total variation. |
| Set readings | [retained_series](BorelReading.lean) passes the series through integration over every measurable set. The vector measure determines the density up to almost everywhere equality. |
| Distributional identification | [lift_identified](PointwiseLift.lean) assumes that the countable measured mode samples agree almost everywhere with pointwise continuous linear functionals on the order-$h$ smooth arrays, including the cutoff action. It identifies the sum with evaluation on the varying test. [series_representatives](Representatives.lean) extracts an almost everywhere convergent subsequence of finite sums. [retained_reading](RetainedReading.lean) identifies this limit using the smooth Fourier expansion at each point. |

The identification is almost everywhere for **each** test. The null set
can depend on the test. No differentiation in $w$, bound uniform in $w$
on the pointwise functionals, or finite total mass of $\mu$ is used.
The density and pointwise representation assumptions are separate. The
norm estimate alone does not require pointwise functionals.

## Retaining a variable without a density

[VectorBox](VectorBox.lean) starts with a common supported-test
bound whose outputs are countably additive complex Banach-valued
measures on an arbitrary measurable space. For each common test one
may choose one budget per assignment. Each budget bounds the sum of
the norms on **every** finite disjoint measurable family. Only their
sum is charged against the common test norm. The empty family is
allowed. [LeastBudget](LeastBudget.lean) takes the infimum and proves
it is a valid budget whenever a finite bound is given.

| Step | Lean result and role |
|---|---|
| Measurable weighting | [ScalarNet](ScalarNet.lean) gives simple approximants in the same closed scalar ball. [SimpleBound](SimpleBound.lean) refines the two value partitions to bound the distance of the weighted measures on each set by the uniform error times the input budget. |
| Construction of the output | [SimpleLimit](SimpleLimit.lean) and [VectorLimit](VectorLimit.lean) supply countable additivity of the limit. [WeightExists](WeightExists.lean) proves existence with the sharp product budget. [Weight](Weight.lean) characterizes it by comparison with every simple approximant and proves uniqueness across input budgets. [IndicatorWeight](IndicatorWeight.lean) recovers ordinary restriction. |
| Summation | [SeriesMeasure](SeriesMeasure.lean) bounds the difference of finite sums by the omitted budget uniformly over measurable sets. [WeightedSeries](WeightedSeries.lean) constructs the vector measure with the absolutely convergent reading on each set and proves its uniqueness for bounded measurable weights. |
| Common estimate | [ModeBudget](ModeBudget.lean) and [VectorAssignment](VectorAssignment.lean) sum over modes before taking the independent suprema. [VectorLift](VectorLift.lean) supplies the supported estimate with the same **liftCost** and $h+p+1$ derivatives. |

The weights are the Fourier coefficients in the periodic variables,
measurable in the retained variable. The theorem constructs the
weighted reading. It does not infer a pointwise Banach-valued density,
a sampling functional at every retained point, or a Radon–Nikodym
property of the target space.

## Remaining analytic inputs

For the physical application one must supply the actual partition,
lifted tests, cutoff functions, affine changes of scale and spin frames.
The displayed estimate applies to those pieces once the local bounds
and the formula for gluing their measured readings have been verified.
The sharper periodic estimate leaves the source's $h+p+2$ assumption
on physical tests in place.
The common estimate itself, the identification of the
physical list, total-variation and spin conventions, the estimates
for the original Ward insertions and the common continuum comparison
remain inputs. The density formulation requires a common reference measure and
integrable representatives. The vector formulation takes countably additive
measure outputs and the common variation bound. To invoke pointwise identification
one must also give the fixed-resolution sampling functionals with their
mode identities. A general vector measure has not been shown here to admit
this representation. This supplement does not change the physical trajectory, the
four antiperiodic axes, the order of limits, the normalization or any
score. The source supplement lies outside the original scope decision.

## Replay

In the [pinned Lean environment](../mass_gap_formal_20261227/README.md#5-reproduction)
run **lake env bash ../overlap_e07_summable_tests_20261230/check.sh**.
The script builds the original finite module and the new modules into
an isolated temporary directory. [Inspect.lean](Inspect.lean) is a
read-only client. It checks owners and kinds for 107 theorems and 39
definitions. It recursively collects their axioms and checks that the
limits and multiplier bound use the indicated summation lemmas and that
the periodic estimate uses the derivative and Fourier arguments.

The remote CPU run used Lean 4.19.0, mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**, and
**lean -j1 --trust=0 -o MODULE.olean MODULE.lean** in dependency order.
All 146 packet declaration reports contain only **propext**, **Classical.choice**
and **Quot.sound**. The **periodic_assignment_limit** query visited 35,225 names, including
library and generated declarations. The **supported_limit** query visited 35,287
and checks for the product, support, gluing and Fourier dependencies.
The **lift_identified** query visited 35,576 names. It checks the
pointwise identification, partition argument and multiplier estimates.
The **vector_lift** query visited 28,701 names. It checks the cutoff
pullback, measurable modes, simple-function refinement, completeness
and countable summation. The indicator and uniqueness results are
checked separately.
[SHA256SUMS](SHA256SUMS) binds the
new source files. The upstream AssignmentTests Git blob is
**8fc8a4dcc85240810a81ee3abc3c36f977265b53**.
These checks do not constitute a separate scientific scope review.
