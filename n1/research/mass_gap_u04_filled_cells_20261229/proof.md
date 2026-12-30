# From a root estimate to one price per cell

Write $V$ for the number of cells, $M$ for the number on a side and
$D_l=M_{0,l}$ for the refinement, so $V=M^4$. In the code
`Scale.d l` means $d_l=\log D_l$, **not** the physical period.
Let $v$ bound the number of level-zero roots per cell. At level $l$
there are at most $Vv e^{4d_l}$ roots. All formulas below are finite
partial-sum estimates and the resulting ball is closed.

## One original set at a time

The [price](FilledBasic.lean) at radius $r$ and cover exponent $a$ is
$r^{|I|}e^{an}c$ for a nonnegative cost $c$, a set of original
labels $I$ and a cover $n$. It is computed **before** any maximum
over the root. At a root and cover, the number of single-group sets
is at most $G(1+n)^4$. For example if $K(1+n)$ bounds each of the
four offset counts, a [code](FilledBoxes.lean) consists of four
offsets, one of $g$ groups and a subset of $p$ places.
We can use $G=K^4 g 2^p$. The code only needs to be injective on
distinct possible label sets. Contributions with the same set are
all counted in its cost.

Use $H_l=\kappa_*d_l$, $a_l=2\delta d_l$ and the radii
$r_l=\rho \exp(-H_{\max(l,q)})$, for an onset $q$ chosen below.
Here $a_l$ denotes a logarithmic reserve in this proof, unrelated
to physical lattice spacing. For the choice in Limits (2),
$\delta=1/(40p)$ and $\kappa_*=\max(\Delta-4,0)+4\delta$.
[FilledSource](FilledSource.lean) takes the single-set estimate at
exponent three with right side
$C\exp((w_I-4+(2|I|-1)\delta)d_l)$.
As $w_I\le\Delta |I|-4(|I|-1)$, the exponent is at most
$|I|(H_l-a_l)$. Thus the [price at exponent two](FilledRadius.lean)
for this set and cover is at most
$C\rho e^{-a_l} e^{-n}$. Only nonempty sets are used here.

[FilledSingle](FilledSingle.lean) sums first over the original
sets at the given root and cover and then over all attained covers.
By [the finite shell bound](FilledFibres.lean),

$$
  (1+n)^4 e^{-n}\le 8^4 e^{-n/2},\qquad
  b=G C\rho \,\frac{8^4}{1-e^{-1/2}},\qquad
  g_l\le b e^{-a_l}.
$$

No factor $V$ occurs. With one distinct unit label at each of $V$
roots a supremum of sums is one, while a sum of separately maximized
terms is $V$. Paying that factor at each root would give an exponent
proportional to $V^2$.

## Mixed outputs

At each mixed occurrence let $m\ge2$ count distinct groups, with
$|I|\le pm$. One [traversal](FilledWalk.lean) visiting separated
arguments gives $n\ge(m-1)A_l$ with $A_l=cD_l^{19/20}$.
Its elapsed cover time is at most $n$. Each extra group costs at
least $A_l$ by the ratio of the physical separation to the traversal
speed. The statement only uses distances along the selected
successive visits and permits returns to earlier groups.

Fix a step $l+1\to l$. Let $T_l$ be the linear cost and $P_l$ the
nonlinear cost per additional hit. For $l\ge q$ use
$$
  2pH_{l+1}+\log(4(1+T_l))\le A_l,\qquad
  a_l\le A_l,\qquad 5d_l\le A_l.
$$
[FilledOnset](FilledOnset.lean) proves existence of one such $q$
from $d_l\ge l\log 3$ and the two linear growth bounds in
[FilledScale](FilledScale.lean). In particular no infinite product
of step constants is needed.

At cover four retain the input radius. At cover two restore
**directly** the extraction radius $r_0$, also on freshly extracted
scalars. [FilledChange](FilledChange.lean) gives entry by entry

$$
 \frac{r_0^{|I|}e^{2n}}{r_{l+1}^{|I|}e^{4n}}
 \le e^{|I| H_{l+1}-2n}
 \le \frac{e^{-A_l}}{4(1+T_l)}.
$$

The final inequality uses $m\le2(m-1)$. It holds before summing
over entries so there is no further sum over the possible values
of $m$ or over new sets of groups.

For the raw estimate write $D=g_{l+1}+q_{l+1}$, where $q_l$
now denotes the mixed norm. [FilledHits](FilledHits.lean) proves
the estimate for a subfamily of independent hit choices by expanding
a product of sums. [FilledTree](FilledTree.lean) also permits fully
adaptive choices. After a particular input is read, the next root,
remaining flags and later choices can all depend on it. An unmarked
budget can be divided among templates. Removing forbidden repeated
labels only increases the absolute sum. [FilledGenerate](FilledGenerate.lean)
then gives the bound $T_l q_{l+1}$ on a linear mixed term and the
following on higher orders, for any finite set $J$ of orders,

$$
  \sum_{j\in J}P_l^{j+1}D^{j+2}\le 2P_lD^2\le D
                  \quad\text{if } P_lD\le\tfrac12 .
$$

[FilledOrders](FilledOrders.lean) includes the estimate
$j^j/j!\le e^j$ for assignments of hits. The analytic tree and
flag estimates that set the budget must still be provided.

## The induction and scale sum

Use $K_0\ge1$ bounding $T_l+2$ at the finitely many steps $l<q$.
The [common envelope](FilledCap.lean) $U_l$ and mixed envelope $W_l$
both equal $K_0^{q-l}$ below $q$. Above and including $q$ use
$U_l=e^{-a_l}$ and $W_l=e^{-A_l}$. Then $W_l\le U_l$ and $P_l U_{l+1}$
is uniformly bounded, say by $L$, since $P_l\le U e^{\delta d_l}$
and the $d_l$ increase. [FilledSmall](FilledSmall.lean) takes
$\rho=(1+4LGC\,8^4/(1-e^{-1/2}))^{-1}$ so $2P_l b U_{l+1}\le1/2$.

Start with no mixed terms at the bare end. If both input bounds
are at most $bU_{l+1}$ then the raw cost is at most
$(T_l+2)bU_{l+1}$. Below the onset the radius is unchanged and
$K_0$ pays this factor. On the remaining steps apply the gain above.
[FilledPromote](FilledPromote.lean) and [FilledFlow](FilledFlow.lean)
give $q_l\le b W_l$ at the **fixed** radius. This also bounds the
moving-radius input for the next step. The [root count](FilledTickets.lean)
and [summation](FilledVolume.lean) now cost at most
$$
  Vv b\left(\sum_{l<q}e^{4d_l}W_l+\frac{1}{1-e^{-\log 3}}\right).
$$
Indeed $e^{4d_l}e^{-A_l}\le e^{-d_l}\le3^{-l}$ on the tail.
Each mixed scalar is charged at its birth level.

## Extracting the filled word

On terminal single-group arrays pay the finite
[change of radius](FilledTerminal.lean) by $e^{p H_{\max(t,q)}}$.
The [scalar estimate](FilledRemainder.lean) sums the one-group
$D_l^{-9/10}$ remainders using the bound on the number of original
sets. Any pending subtractions below $t$ must also be included.
[FilledAccount](FilledAccount.lean) combines these quantities to
give $V C_*$, with $C_*=$ `Plan.cost` in [FilledPlan](FilledPlan.lean).

For a subset of marked entries, actual operator order can change
every term. [FilledAction](FilledAction.lean) multiplies the norm
bounds in that order. [FilledSigns](FilledSigns.lean) cancels the
factorial number of orders against the exponential divisor. Distinct
packing choices need no such divisor. If a subset contributes, its
total label degree is exactly $k$. Sum the weighted costs over all
subsets including forbidden ones, obtaining
$\prod_i(1+w_i)\le\exp(\sum_i w_i)$. [FilledPacking](FilledPacking.lean)
and [FilledPoint](FilledPoint.lean) give, for the background cost $e^{Vu}$
and an observation majorant $Y$,

$$
  \|F\|\le Y\left(e^{u+C_*}/r_0^{k_0}\right)^V,\qquad k\le k_0 V.
$$

The bracket is `Plan.base`. [FilledReading](FilledReading.lean)
preserves the bound under closure, and [FilledIntegral](FilledIntegral.lean)
integrates it against the reference law. For the pure lattice
integral $Y=1$. For additional observations an $L^1$ estimate on
$Y$ against that law is needed. A product formula for that estimate
would require a separate proof of the relevant independence.

[Source guide](sources.md) · [Physical inputs](bridge.md) · [Scope](README.md)
