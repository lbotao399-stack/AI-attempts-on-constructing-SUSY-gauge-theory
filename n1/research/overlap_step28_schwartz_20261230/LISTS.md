# A simultaneous finite-volume problem

[Feasibility.criterion](ChargeLimit/FiniteCriterion.lean) locates a remaining
existence question on individual volumes. It is an equivalence **within**
the class of bounded charged laws with a common triple and the prescribed
short-distance comparisons. [The full target](README.md) permits more general
laws. The forward implication [Feasible.construct](ChargeLimit/FiniteCriterion.lean)
has exactly the article's `Paper.SuperYangMills` as conclusion.

## Inputs and conclusion

Fix `B`, a dense countable test family, and a [`Choice`](ChargeLimit/Demands.lean).
The choice contains a smooth cutoff, one patch per order, the triple $(z,y,w)$
with $w\ne0$, a probe $g$, positive scales $r_q$ tending to zero, and
multipliers $d_q$ matched as in [FreeRunning.lean](ChargeLimit/FreeRunning.lean).
The scales are physical comparison scales. They are independent of the index
of a regulating box.

A `Box` contains one positive integer $N$, spacing $a>0$, coupling $\beta$,
and a graded $26\times26$ matrix. Its table uses the exact signed integral
of the article on the antisymmetrically expanded matrix.
[Demand](ChargeLimit/Demands.lean) lists ten kinds of constraints. The
predicate [`holds`](ChargeLimit/FiniteLists.lean) evaluates one on one box.

| Constraint | Reading or inequality |
|---|---|
| `scale` | Upper bound on $a$ and lower bounds on $Na$ and $\beta$ |
| `distribution` | A finite set of weighted joint test bounds, described below |
| `frequency` | One finite linear combination against the spectral seminorm cost |
| `reflection` | Lower bound on the real part and small imaginary part of one full Gram reading |
| `rotation` | A weighted comparison on two ordered charts |
| `row` | A projected adjoint inequality with fixed averaging and reconstruction resolutions |
| `clock` | The scalar vacuum Ward test |
| `ward` | One equation tested on one coded ket |
| `pair` | Distance to the prescribed normalized free pair mean |
| `double` | Upper bound on the real part of the normalized reflected double |

[`Complete`](ChargeLimit/FiniteLists.lean) specifies the scope of a set
$S$ of such demands. For example, the integers in the row estimate must work
for **all** input letters, kets and errors at a given label list. Each input
and error can use its own finite average. The reconstruction resolutions
must be unbounded for that average. For the double the requirement is for
all sufficiently large fixed separations, every tolerance, then all
sufficiently small comparison scales (a threshold depending on separation
and tolerance). No ordering of limits is imposed by the numerical size
of the box supplied for any one finite list.

The hypothesis `Feasible B C` is

$$
  \exists S\ \mathrm{complete},\quad
  \forall F\subset S\ \mathrm{finite},\quad
  \exists X\ \mathrm{a\ box},\quad
  \forall q\in F,\quad \mathrm{holds}(C,X,q).
$$

In particular, success with one box per inequality would leave the
simultaneity problem open. The theorem proves this hypothesis equivalent
to a **single** sequence of boxes realizing the prescribed comparisons and
an interacting Wightman law with the common supercharge coefficients and
essential boundedness of each word moment. To go forward, enumerate the
countable $S$, solve all finite prefixes, and use [the subsequence theorem](RAW.md).
The reverse implication collects every eventually satisfied constraint.
The exactness of the [finite-regulator tests](RAW.md) makes this collection
complete. Any finite subset is then satisfied on a common tail.

## Why a panel bound is finite at a given box

The lattice table at fixed order and grid is a linear combination of finitely
many site evaluations. Their coefficients may have any sign or phase.
For a fixed compact panel and finite set of jet indices $J$, enlarge $J$
by $(0,0)$ and write $b_i$ for the sum of those Schwartz seminorms on
sample $f_i$. At a grid point $x$, the sequence $f_i(x)/b_i$ has sup norm
at most one, with value zero if $b_i=0$. The identities before division
are restored exactly, even at zero.

Take the span of these sequences over the entire grid. It has finite
dimension before any knowledge of the expectations. Its unit sphere is
compact and covered by the open sets $|v_i|>1/2$. A finite subcover
gives a set of indices $I$ such that for every vector in the span

$$
  \sup_i |v_i| \le 2\max_{i\in I}|v_i|.
$$

The zero-dimensional case uses the implication form of
[`norming`](ChargeLimit/Norming.lean), allowing $I$ empty.
[`Panel.controls`](ChargeLimit/AtomicPanel.lean) applies this to the
normalized readings. [`Panel.finite_bounds_iff`](ChargeLimit/FinitePanel.lean)
restores the full panel estimate from finite checks with constants chosen
before the regulator. Density and continuity extend the bound and finitely
many early regulators do not affect boundedness.

The index set can depend on the grid, the panel and $J$. Classical choice
enters here and in other analytic test data. Each constraint touches finitely
many signed readings, but the constants may involve continuum quantities,
including a quotient seminorm and the reference integrals. This is an
existence theorem. No finite sublist has been shown to force the whole
problem, no algorithm for choosing the lists is assumed, and the required
uniform solvability for the physical action remains open.
