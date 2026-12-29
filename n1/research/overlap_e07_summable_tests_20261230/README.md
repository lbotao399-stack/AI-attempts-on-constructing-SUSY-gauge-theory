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
All convergence assertions about basis expansions are explicit **HasSum**
hypotheses, so no completeness assumption on the target space is needed.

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

## Remaining analytic inputs

One still has to supply the local Fourier decomposition, its convergence
in the specified test norm, and the uniform estimates on individual
coefficients and basis functions. The summability conclusion alone does
not establish a differentiability statement on the original test space. The common estimate itself, the identification of the
physical list, total-variation and spin conventions, the estimates
for the original Ward insertions and the common continuum comparison
remain inputs. To apply the operator version to Borel multipliers one must
still prove measurability, the total-variation operator bound and
agreement with the fixed-cutoff distributional reading. This supplement does not change the physical trajectory, the
four antiperiodic axes, the order of limits, the normalization or any
score. The source supplement lies outside the original scope decision.

## Replay

In the [pinned Lean environment](../mass_gap_formal_20261227/README.md#5-reproduction)
run **lake env bash ../overlap_e07_summable_tests_20261230/check.sh**.
The script builds the original finite module and the new modules into
an isolated temporary directory. [Inspect.lean](Inspect.lean) is a
read-only client. It checks owners and kinds for 11 theorems and three
definitions. It recursively collects their axioms and checks that the
limit and multiplier bounds use the indicated summation lemmas.

The remote CPU run used Lean 4.19.0, mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**, and
**lean -j1 --trust=0 -o MODULE.olean MODULE.lean** in dependency order.
All 14 new declaration reports contain only **propext**, **Classical.choice**
and **Quot.sound**. The final query visited 13,595 names, including
library and generated declarations. [SHA256SUMS](SHA256SUMS) binds the
new source files. The upstream AssignmentTests Git blob is
**8fc8a4dcc85240810a81ee3abc3c36f977265b53**.
These checks do not constitute a separate scientific scope review.
