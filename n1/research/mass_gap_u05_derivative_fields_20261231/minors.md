# Finite matrices for derivatives and null fields

Use the [notation for readings](probes.md), and assume one realization
of the smooth separated words. For one selection, direction, level $n$
and input $V\in E_n$, the unknown belongs to $X=E_{n+2}$. Let $d=\dim X$.
Each probe gives a column response $a_p(W)$ to $W\in X$ and a desired
entry $b_p=b_p^\mu(V)$. These entries depend on $(i,N)$.
All entries of any one matrix use **the same cutoff pair**.

## What has to be checked

For each input basis label [`testLabel`](Duality.lean#L195) and each list of $m$ distinct
probes with $1\le m\le d+1$, test the implication

* If every ordinary $m$ by $m$ determinant using basis columns of $X$
  is tiny on that list,
* then every determinant on the list with first column $b$ and the
  remaining $m-1$ columns ordinary is tiny.

This is [`Panels`](Determinants.lean#L264). Repeating basis columns is harmless.
[`goal_minors`](Leaves.lean#L73) proves the equivalence with existence of the derivative
operators when the test holds at every selection, direction and level.
The input basis suffices by linearity of the **limiting** table.
The proof needs convergence for each fixed column. It uses no
continuity in a cutoff-dependent choice of column.

Here is the key rank argument. By [`det_zero_iff`](Determinants.lean#L128), tiny determinants
are exactly those whose limiting determinants vanish. Multilinearity
in [`ordinary_basis`](Determinants.lean#L227) and [`augmented_basis`](Determinants.lean#L241) permits arbitrary fixed
columns. If the limiting equations are solvable, the extra column is
just one such column. Conversely, write $r$ for the rank seen by all
the limiting rows on $X$. Choose $r$ independent rows and normalize
$r$ ordinary columns to an identity block on them by [`anchor_exists`](Interpolation.lean#L61).
Append one further row. All ordinary determinants of order $r+1$
vanish. Expanding the extra determinant gives the error of interpolating
that row from the block, by [`Anchor.det_border`](Determinants.lean#L37). Its vanishing gives
a solution for every row at once. For $r=0$ this says the new entry
itself has to vanish.

In particular [`common_rows`](Leaves.lean#L181) supplies the **same** normalized columns
$w_j$ and probes $u_j$ for every target at this selection and level.
The directly testable error in [`Predicts`](Interpolation.lean#L117) is

$$
 b_p(i,N)-\sum_{j=1}^r b_{u_j}(i,N)\,a_p(w_j;i,N).
$$

Checking all these errors for one target is equivalent to fitting that
target. Only the limiting block is normalized. No inverse at finite
cutoff is required.

## A bounded fit and a certificate of failure

One can instead use [`FiniteFit`](Linear.lean#L122). For each list $u$ of at most $d+1$
distinct probes there must be finitely many fixed $w_l\in X$ and a
fixed $C\ge 0$, allowed to depend on that list, with the following
property for every $\delta>0$. For arbitrarily large $i$, for
arbitrarily large $N$, **one** vector $c$ satisfies

$$
 \sum_l |c_l|\le C,\qquad
 \left|b_{u_j}(i,N)-\sum_l c_l a_{u_j}(w_l;i,N)\right|<\delta
 \quad\text{for all }j.
$$

The vector can vary with both indices and the tolerance.
[`error_bound`](Linear.lean#L145) gives a limiting residual smaller than $(C+2)\delta$
when each fixed entry also has error below $\delta$.
The image in the finite vector of probe values is a closed linear
subspace. Hence [`solve_local`](Linear.lean#L185) gives an exact limiting solution on
the list. A basis of augmented rows selects at most $d+1$ rows that
determine every other equation by [`determining`](Linear.lean#L24). This proves
[`fit_iff`](Separated.lean#L154). The converse needs just one fixed column with coefficient
one. The [collapsing example](checks.md) explains why dropping $C$
would invalidate the argument.

For an equally finite obstruction, seek a selection, direction,
level, input basis label and at most $d+1$ distinct probes admitting
**fixed** complex weights $z_j$ such that

$$
 \sum_j z_j a_{u_j}(W)\longrightarrow 0\quad(W\in X),\qquad
 \sum_j z_j b_{u_j}\longrightarrow 1.
$$

Both limits mean tiny errors. There is no complex conjugation.
[`obstruction`](Leaves.lean#L170) proves this condition necessary and sufficient for
failure of **every** possible installation of the derivative maps.
[`failure_iff`](Duality.lean#L228) sharpens the witness size to $r+1$, where [`rank_identity`](Duality.lean#L166)
gives $r=d-\dim(\ker T\cap X)$. The bound is sharp in general.
The equations $x_1=\dots=x_d=0$ and $\sum_j x_j=1$ are incompatible
but any $d$ of them have a common solution by [`sharp`](Linear.lean#L66).

## Joint test with the free count

Here the ordinary response [`responses`](ColumnRank.lean#L127) at level $n$ uses $E_n$ itself.
Put

$$
 d_n=\dim E_n-\dim(\mathrm{freeNull}\cap E_n).
$$

By [`raw_drop`](ColumnRank.lean#L149), [`Drop`](ColumnRank.lean#L95) at size $m$ means the response rank is
strictly less than $m$. The empty determinant is one. Therefore even
a zero free count is handled without a positivity assumption.

| Condition at every selection and level | Meaning for a realization |
|---|---|
| [`UpperTests`](ColumnRank.lean#L300) at $d_n+1$ | At least as many null fields as in the free theory by [`equations_iff`](ColumnRank.lean#L303) |
| [`Retains`](Survival.lean#L43) at $d_n$ | At least one determinant at that size fails to be tiny |
| [`Counts`](ColumnRank.lean#L261) combining the two | Equality of both null dimensions by [`exact_iff`](ColumnRank.lean#L277) |
| [`ExtraTests`](ColumnRank.lean#L265) at $d_{n+2}+1$ given the counts | All desired insertions lie in the response space of $E_{n+2}$ |

Together the last two conditions are necessary and sufficient in
[`joint_iff`](ColumnRank.lean#L310). Here the response rank is known, so only one extra
size is needed. [`joint_before`](ColumnRank.lean#L321) proves the equivalence before
choosing the smooth realization, from the small lattice data, energy
choice and grid. It keeps those lattice data valid after installation.
