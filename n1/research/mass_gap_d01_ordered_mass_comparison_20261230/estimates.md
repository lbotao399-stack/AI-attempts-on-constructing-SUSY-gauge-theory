# What would prove comparison at the prescribed mass?

The theorem [`ordered_and_plain`](Result.lean) is conditional.
Here are its inputs in the normalization of the lattice
statement. No estimate is imposed on an inverse vacuum
on a complex contour. The disk estimates concern the
functions [constructed from the original integrals](construction.md).

## The two compensated changes

At a fixed period and cutoff take the same regular numerical
exponent $\phi$ for all words of the specified class, including
the vacuum. Write

$$
 \chi(s)=\frac{\exp(\phi(0)-\phi(s))}{Q(0)},\qquad
 \Delta F(s)=\chi(s)F(s)-\chi(0)F(0).
$$

Here $s=1$ is the supplied bare mass and $Q$ is the empty word.
In particular $\chi(0)Q(0)=1$ by the finite reference theorem.
Use the true $Q(0)$, including its dependence on size and
coupling. This convention agrees with extraction of the
numerical terms in
[Analytic §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/analytic.md#3-exact-normalization)
when $\phi(s)=b_N(\rho s)$. The pressure itself can be large.

For $F$ regular on the open disk of radius two and continuous
on its closure, a [`Budget A F`](Budget.lean) accepts either
of these bounds.

1. For every **finite** $d$,
   $\sum_{j<d}2^j|F^{(j)}(0)/j!|\le A$.
   The same $A$ must work for every $d$.
2. A positive-degree series representing $F$ on $|s|=2$ with
   absolute sum there at most $A$.

For the first alternative, [`TaylorBudget.bound`](Taylor.lean)
passes the bound to the open disk by convergence of the Taylor
series there, and to the boundary by continuity. No convergence
of the Taylor series on the boundary is needed in this step.
[`Coefficients.bound`](Series.lean) proves the second estimate
by the norm inequality for a summable series. Either controls
the absolute mean on the circle.

For the ordered amplitude $P_w$ set $c_w=P_w(0)/Q(0)$.
Suppose $|c_w|\le K$, and $\Delta P_w,\Delta Q$ have budgets
$a,b$, with $b\le1/2$. By [`Compensator`](Compensator.lean)
the defect is $\Delta P_w-c_w\Delta Q$. The short circle
bound therefore gives

$$
 \left|\frac{P_w(1)}{Q(1)}-\frac{P_w(0)}{Q(0)}\right|
 \le 2(a+Kb).
$$

[`original_test`](Original.lean) and [`CoefficientWindow`](Cutoff.lean)
state this for a whole class. The zero-mass bound $K$ is
also retained for shorter words.

## The contact estimate includes degree zero

Take a path $H_w$ of insertions whose value at one is the
plain product with its provisional subtraction **minus**
the ordered product at the same mass. Write $P_{H_w}$ for
its amplitude. [`rawTest`](Raw.lean) requires the first,
finite-sum budget on $\chi P_{H_w}$ itself, **including**
the constant term. A bound solely on the change would miss
the original contact. With budget $c$, the same denominator
estimate [gives](Denominator.lean) a normalized error at most
$2c$ for the two products at one. The independent hypothesis
`ContactIsLower` at zero mass compares the reference fields.

## Quantifier order and the remaining input

[`Stencils`](Stencil.lean) asks for a seminorm order
$r(\mathcal V,k)$ before the period is fixed. For all
sufficiently large periods $i$, take any finite allowed
labels $\mathcal V$, word length bound $k$, positive separation
$\delta$ and test bound $M$. One then needs $K\ge0$ and
three sequences $a_N,b_N,c_N\to0$ **at that period**, valid
for every word in the same class, including subwords, on a
common cutoff tail. The symbol $b_N$ in this list is the
vacuum error budget, distinct from the numerical exponent in
Analytic §3. The path of each letter and the exponent can
depend on the chosen class and the cutoff. The maps and
subtractions in the endpoint identities are the given ones
throughout.

For the narrower conclusion `MassComparisonO` alone the
[ball version](Windows.lean) suffices. The order can then
be chosen after the ball and separation. The comparison on
interior boxes implies this version once the period is large
enough to contain the given ball with its margin.

### Relation to the source notes

The [trajectory](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/mass_gap_d01_common_residual_trajectory_20261229/trajectory.md#1-taking-the-conditions-together)
prescribes $b=a\rho$, $\rho=L^{-\lceil\sqrt u\rceil}$,
$u=\lceil N^\theta\rceil$. Taking $s$ to complex mass
$\rho s$ in physical units accounts for the Taylor weights
$2^j$ in the variable $s$. The [mixed estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/mass_gap_d01_common_residual_trajectory_20261229/products.md)
prescribe the finite projected orders and the tail, including
the terms with the external profiles. In particular the
tail argument is needed even if the list of nonempty
projections is short. The
[contact calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/overlap_contact_is_lower_20261230/README.md#5-the-small-positive-mass)
addresses the undivided difference with a contact insertion.

A Lean application to those notes still needs the actual
mixed coefficients identified with the above functions,
the common bounds uniform over each class and the massless
contact input. The proof here does not infer a formal
Taylor budget from a bound just on the real axis, from
finitely many low orders or from the score of the source
route. The [free mass theorem](positive/README.md) uses a
different choice of $b$ and needs none of those analytic
budgets for its comparison.
