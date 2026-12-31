# Real translations without a grid hypothesis

Let $S$ be the limit in `LimitIs R S`. Fix finitely many labels and
time-ordered compactly supported tests $f$. Write
$T_y f(x)=f(x-y)$. We prove

$$
 S(A,T_y f)=S(A,f), \qquad y\in\mathbb R^4.
$$

The conclusion concerns smeared, time-ordered words. At the level
of point functions there is a further argument below.

## One support space at a time

There are [closed support neighbourhoods](OpenSupports.lean)
which still give strict time ordering and admit all sufficiently
small translations of the tests. Work in the product of the closed
Schwartz subspaces on those supports. The finite-cutoff correlation
functions are continuous and multilinear. The definition of the
limit gives eventual boundedness in the cutoff on a period tail
that may at first depend on the test tuple.

[`period_control`](PeriodControl.lean) uses the lattice
`ChargeWitness.baire` theorem in exactly this order. It gives a
period tail on which there is a common bound on a neighbourhood
of zero for all sufficiently large cutoffs. Scaling gives one
finite set of Schwartz seminorms and a constant **for each fixed
period**. The set, the constant and the cutoff threshold may
depend on that period. This suffices for [`small_motion`](Stability.lean).
When $y_N\to 0$ the difference on moving all the tests by $y_N$
goes to zero at the inner limit. There is no exchange of a limit
with a supremum over periods.

## The integer direction

For physical spacing $a_N$ take the lattice vector

$$
 d_\mu=\left\lfloor y_{\mu+1}/a_N\right\rfloor ,\quad
 z_N=\operatorname{latticeVec}(d)-y .
$$

The index is taken modulo four. In particular lattice direction
3 corresponds to Euclidean direction 0. Every component of $z_N$
lies in $[-a_N,0]$, including for negative displacements. See
[the floor estimate](Rounding.lean). For every sufficiently large
fixed box the original and rounded supports are eventually inside
it. The [finite translation theorem](FitsShift.lean) identifies
the rounded correlation with the original one. Apply the small
motion result to the fixed tests $T_y f$ and the motions $z_N$.
Uniqueness of the inner limits and then the outer limit proves
[`invariant`](AnyTranslation.lean).

## From smeared words to distinct points

The translated kernel has the same point clauses by a change of
variables and the preceding identity. For uniqueness, take the
[difference kernel](Difference.lean) at positive arity and use
the original vacuum at arity zero. If the difference is nonzero
at a strictly ordered tuple, multiplication by a complex scalar
makes its real part strictly positive on a neighbourhood.
[Nonnegative smooth bumps](Bump.lean) supported there have
a [strictly positive integral](Detect.lean) after multiplication
by that scalar. This contradicts the vanishing ordered smearings.

[`ordered_nullspace`](DetectNull.lean) uses the existing graded
exchange and distinct-point continuation argument to pass from
strict order to all distinct tuples. At arity zero both vacuum
integrals equal one, so the common weight can be cancelled.
This proves [`unique_point`](Unique.lean), and hence
[`translations`](Leaves.lean). It does not determine a contact
term on the diagonals.
