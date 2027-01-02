# Independently compilable proofs

Each file imports Mathlib alone. Compile any listed file from CompactGauge
in the matching prebuilt Lake environment. Use the actual Lean executable
and that environment's package search path. For example, with the absolute
path to CompactGauge in `C`, run inside the Lake project

```sh
LEAN="$(lake env which lean)" LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  python3 -I -B "$C/lean/check.py" Coercivity
```

Omit the last argument to check every module. The driver compiles into
a fresh directory with trust zero, implicit parameters disabled and warnings
as errors. A separate Lean process imports that output and prints the
axioms of each listed theorem. The allowed set is `propext`,
`Classical.choice`, `Quot.sound`. Both local environments passed.

| Lean | Mathlib commit |
|---|---|
| 4.19.0 | c44e0c8ee63ca166450922a373c7409c5d26b00b |
| 4.32.0 | 81a5d257c8e410db227a6665ed08f64fea08e997 |

The check uses the installed Mathlib objects and checks its Git revision.
It leaves the external packages and compiler as trusted inputs.
There is no independent kernel replay or credit on the SU(2) readiness
score. These proofs can be used without the large flow import graph.
All declarations are in `CompactGauge`. Status **缺乏交叉检验**.

## First lifted matrix

[Coercivity](Coercivity.lean) implements the first section of
[the lifted inverse](../proofs/lift.md) in homogeneous form.
For a test vector $v$, use $n=\|v\|$, $q=\|Qv\|$,
$d=\|Dv\|$, $s=\|Sv\|$, $y=\langle v,Sv\rangle$,
$w=\langle v,Wv\rangle$ and $e$ the direct-sum internal edge norm.
The real inner product is the real part of the complex one.

* `centered_gap` derives $n^2/95\le d^2+q^2$ from the transported
  cell, edge energy, spectral interval and polar estimates. It handles
  $e\le15n/16$ by controlling the cross term and uses the edge
  estimate directly in the other case.
* `inverse_of_form` derives the two-sided inverse and its bound from
  the form bound on a finite real inner product space, including
  dimension zero.
* `lifted_inverses` combines them at every nonnegative mass for the
  lift and its adjoint. Its remaining inputs are the microscopic
  estimates above, the contraction of $D$, the real mass identity
  and adjointness. Instantiation on the lattice requires proving
  those hypotheses for the actual link matrices and paths in Lean.

## Simultaneous selection

[Selection](Selection.lean) proves `common_subsequence` from convergence
in measure to the prescribed constant for each test. The conclusion
has one strictly increasing subsequence outside the almost-everywhere
quantifier and one common set of full measure for all tests. In
[the vacuum argument](../proofs/vacuum_choice.md) the required
concentration follows from the reflected square by taking the scale
limit before the large time limit. The Lean proof covers the
countable extraction from that input.

## Adjoint graphs

[Adjoint](Adjoint.lean) proves `heat_adjoint`. For smoothing operators
with range in the common domain, tending strongly to the identity,
it uses symmetry of the smoothers, commutation with one row and
the form pairing on the common domain. It proves equality of the
closed partner graph with the adjoint relation and uniqueness of
the output. [The charge proof](../proofs/charge_graphs.md) supplies
these hypotheses analytically and tests also on $ix$ for the full
complex pairing. The theorem needs no norm bound on the generator
and no spectral gap.

## Real stress averages

[Averages](Averages.lean) proves `stress_sum` on an arbitrary
real inner product space. From the one-sided pair bound at scale
separation $m$ of $C/8^m$ it gives a squared norm bound $9Cn/7$
on the unnormalized sum of $n$ vectors. The
[real stress calculation](../proofs/physical_momentum.md) supplies
that input from the sixth-power spectral estimate and divides by
$n^2$. Complex vectors use the real inner product.

## Separating tests

[Detection](Detection.lean) proves three estimates on arbitrary
normed spaces. In [the microscopic projection](../proofs/microscopic.md),
take the actual lower bound $m=c_\eta H_N^{1-2\eta}$.
Then `reflected_coefficient` gives (5) from the bounds
on the whole equation and on the discarded part. Complex arrays
are viewed as real spaces, using a real coefficient in the
reflection basis. For a complex coefficient the same estimate
applies after rotating the whole row and its error by the
opposite phase. In [the incidence proof](../proofs/reduction.md)
take $d=1/(2\|P^{-1}\|)$ for a nonempty output system and
$\epsilon=C_{D_0}H_N^{-1/20}$. Then `incident_absorption`
bounds the unknown contact vector even with its norm in the
error. The reflected lower bound, the detection matrix and
the error estimates remain analytic inputs to the two lemmas.
In [the short torus calculation](../proofs/short_box.md),
`trace_elimination` removes the divergence of $S$ on the whole
vector of probes. It proves the bound after taking $u=D_S$,
$v=D_T$, $p=p_1^1$, $q=p_2^1$ and $a,b$ the differences of
the two coefficients. Its assumptions are (2) there and the
two finite pairing estimates at the end of that calculation.

The fourth theorem in that file, `split_detected`, proves existence,
uniqueness and the quantitative estimate (3) of
[the three tests](../proofs/detector.md). Use the five-dimensional
parameter space with its first three columns mapping to the fixed
test subspace and the last two to the images of the summation
identities. The two separate column systems must have full rank
in their own input coordinates. This is the joint-kernel hypothesis.
The theorem derives the invertibility of their sum from the lower
and upper test estimates. The three wave calculations and the
variation bound on the two images remain analytic inputs.

## Incident products and the zero digit

[Incidence](Incidence.lean) checks three finite arguments.

* `vacant_third` finds a common level for $b$ paths among
  $b+1$ levels. Its input says a hit requires leaving the terminal
  thirds at this digit after all preceding digits were terminal.
  [The geometric proof](../proofs/corners.md) checks this for axes
  1 and 4 and excludes the other two. [The route tests](../checks/intervals.py)
  evaluate the actual directed runs on three finite grids.
* `incident_inverse` cancels the added blocks of
  [the physical exponent](../proofs/repetitions.md) over any
  commutative ring with square-zero entries. The even combinations
  of fields with their ordered sources have this property.
* `mask_centering` proves restoration and the masked moment
  identity (2) of [the measured prescription](../proofs/corners.md).
  The input is nilpotence above the degree of the label set.
  Every term of larger degree uses an index twice. After taking
  scalar entries in the tensor slots, use subset convolution in
  the commutative algebra of labeled coefficients. The mask fixes
  the empty coefficient. The short-interval integral giving the
  numerical moment remains an analytic input.

## Joint rotation at a corner

[Corner](Corner.lean) gives two theorems for a graph with arbitrary
vertex and edge types. Edges can repeat in either direction.
The group product uses the last edge on the left.

* `walk_rotation` proves cancellation of every intermediate vertex
  action, by induction on the directed path including backward steps.
* `open_end` proves zero average for one open path ending at the
  chosen vertex. The spectator paths can share edges with it,
  go through that vertex and be tested jointly by any function.
  Their ends must be elsewhere. The inputs are invariance of the
  average under that vertex rotation, compatibility with the group
  action, and absence of fixed vectors except zero. In the
  [terminal test](../proofs/junctions.md) these come from the
  joint Haar comparison and simplicity. With the low links fixed
  one can first take the remaining entries as the input vector,
  then apply the fixed linear functionals. The theorem makes no
  assumption of independence between path products and does not
  check the analytic error of the Haar comparison.
