# How many shell measurements have to agree

Fix a selection, a marked test $g$, a compact plateau $F$, a
reduced spectator word $w$ away from the plateau, and another
compact plateau $F_0$ for the same test with no spectators. These
data make one [`Shell`](Shells.lean#L88). Write $\Phi(F,w)$ for the ordered flux,
and $L_w(W)=\langle W(g)w\rangle$ for a possible ordinary
insertion. All of them are two-index arrays on the chosen selection.

## Test at an origin

For $V=e_{nj}$ let $d=n+3$ and $b=\dim_{\mathbb C} E_d$. Use
**any family of at most $b+1$ shells**, with repetitions allowed.
Selections, marks and spectators can all differ across the family.
Find a **single** $W\in E_d$ for this family. For each shell there
must be a scalar $z$ for which all three arrays are Tiny,

$$
 \Phi(F,\varnothing)-z,\qquad
 \Phi(F_0,\varnothing)-z,\qquad
 \Phi(F,w)-L_w(W)-z\langle w\rangle .                               \tag{1}
$$

These are [`baseline`](Shells.lean#L98), [`matched`](Shells.lean#L106) and [`localTests`](Shells.lean#L111). Neither
$W$ nor $z$ can vary with $i,N$. The field can initially depend on
the family. The condition is imposed for *all* families within the
size bound. It still involves an infinite range of selections and
tests and an asymptotic estimate for each. It is not a finite
simulation criterion for a continuum limit.

## Why the two empty readings suffice

At every cutoff the [vacuum bracket and the one-point bracket](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Ward.lean#L89-L101)
are $1$ and $0$. Therefore a full fit gives both baselines exactly
in the sense of Tiny, by [`reading_empty`](Spectators.lean#L117) and [`fits.matched`](Shells.lean#L116).
Conversely [`empty_unique`](Spectators.lean#L122) makes the baseline scalar for a single
mask unique, [`baseline.agree`](Shells.lean#L141). Fix a selection and mark. If there
is an admissible empty plateau, fix one. Use [`localTests.once`](Shells.lean#L124) with
empty spectators, that plateau and *any other* admissible empty
plateau as the two masks. The same scalar must work on all of
them by comparison with the fixed plateau. If none exists, there
can be no valid spectator plateau either and the choice zero works.

This gives [`anchor`](Shells.lean#L102) and [`localTests.anchor`](Shells.lean#L145). Choose these
numbers simultaneously, [`anchored`](Shells.lean#L160) and [`localTests.anchored`](Shells.lean#L164),
writing $U(s,g)$ for the result. By [`matched_iff`](Shells.lean#L169) every instance
of (1) must now use this value on its active shell. Conversely
with fixed $U$ the last difference supplies all the data.
The passage from a solution on every shell to [`fits_iff`](Shells.lean#L177)
uses $F_0=F$, since any spectator plateau is valid with empty
spectators as well. No product of an asymptotically small
difference with a possibly unbounded word has been dropped.

## Why the field can be chosen once

For a general finite-dimensional $X$ and arbitrary target $Y$,
consider a family of equations $A_p x=b_p$ with linear $A_p$.
A solution exists exactly when one exists for every family of at
most $\dim X+1$ equations, [`few_rows`](Responses.lean#L21). To see this, compose each
row with every algebraic functional on $Y$. The [scalar determining
argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/README.md) picks at most $\dim X+1$ scalar equations.
A solution on their underlying rows solves all scalar equations and
hence the original ones by separation. Repeated rows do no harm.

Apply this with $X=E_d$ and

$$
   Y=\mathbb C^{\mathbb N\times\mathbb N}/\{u:\ u\text{ is Tiny}\}.
$$

Use [`Stream`](Responses.lean#L37), the linear subspace [`negligible`](Responses.lean#L39) and the
quotient equality in [`few_streams`](Responses.lean#L45). The two ingredients of
the equation are the linear [`ordinary`](Tests.lean#L37) map and the [`centred`](Tests.lean#L47)
array $\Phi(F,w)-U(s,g)\langle w\rangle$. Their equality in the
quotient is exactly [`match_linear`](Tests.lean#L52). Thus [`local_iff`](Tests.lean#L63) supplies
one $W$ working for **all** shells. This proof needs no topology
on the quotient and no rank lower bound on $L_w$.

In a general linear problem the last row really can be necessary.
In $b$ dimensions prescribe $x_j=0$ for each $j$ and
$\sum_j x_j=1$. Every subfamily of size $b$ is soluble.
[The finite checks](checks.md) include this example with nonconstant
arrays in the quotient. This does not assert sharpness for the
particular SU(2) responses.

## One variation on all selections

Require (1) in this form for every origin, [`testsFor`](Tests.lean#L87). An
endomorphism satisfying the flux identity and overhead one,
[`acts`](Tests.lean#L91), gives the tests by [`acts.tests`](Tests.lean#L94). Conversely use a
solution of [`local_iff`](Tests.lean#L63) at each origin. Its weight bound is
automatic from the domain $E_{n+3}$. The [extension argument](variation.md)
then constructs a variation satisfying the full identity at all
labels, [`testsFor.build`](Tests.lean#L99). Consequently

$$
 \exists\delta\ \mathrm{acting}
 \quad\Longleftrightarrow\quad\mathrm{testsFor}
 \quad\Longleftrightarrow\quad
 \exists\delta\ \mathrm{acting\ and\ commuting\ with\ every}\ D_\mu .
$$

These are [`ward_test`](Tests.lean#L110) and [`commuting_test`](Tests.lean#L114), with the chosen
splitting and compatible coefficients. If a variation is already
given, [`sharpen`](Tests.lean#L118) produces a commuting one agreeing with it on
the origins. The two can differ on other labels. What that
difference means for reconstruction is proved in
[the uniqueness argument](identity.md).
