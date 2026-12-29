# Counting the local sites before any cancellation in their positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. An entropy bound

Write $u,v,c$ for the numbers of
$O,E,C$ sites of [Sites](sites.md),
respectively. The fixed centers are
at most polynomially many in $y$.
Sum over all $n=u+v+c$ variable sites
in the period, with the actual diagonal
assignments allowed. Only use assignments
with the physical gap required there.
For the count ignore any restrictions on
the positions imposed by the masks.

Give each variable site one outgoing
arrow to a nearest **other** site or
fixed center in the labeled list, using
a fixed tie rule. Use the distance (1)
of Sites, floored at one. There is at
least one fixed center, and the number
of possible arrow lists is polynomial
in $y$. Give each variable a dyadic
radius $R_i$ with $R_i\le d_i<2R_i$,
using the same choice on ties. There
are at most $C(1+\log M)^n$ lists.
At fixed arrows and radii the number
of assignments has the upper bound
$$
                         C\prod_i M^2 R_i^2.                       \tag{1}
$$
Indeed every orbit follows a tree to
a fixed center or to a cycle of at
least two variables. On a tree edge
with the parent already fixed, the
child has at most $C R_i^4$ choices,
which fit $C M^2R_i^2$. All distances
on one directed cycle are equal. Each
next site could have chosen the previous
one, so the distances cannot increase
around the cycle. For a cycle of $b\ge2$
vertices of common radius $R$ choose
one vertex freely, then at most $b-1$
points within distance $2R$ of one
already chosen. This costs
$$
       C M^4 R^{4(b-1)}
                 \le C' (M^2 R^2)^b,                              \tag{2}
$$
since $R/M$ is bounded. Count its
incoming trees as above. This also
covers a tie at zero actual distance.
Using one free vertex per **variable**
would lose (1) on close pairs.

## 2. The absolute site sum

Let $\mu_{\boldsymbol v}$ be the
coefficient of Sites with the remaining
assignment data fixed. Keep as separate
cases the actual microscopic local
weights, with polynomial envelopes
suppressed.

| Direction | Site power | Origin |
|---|---|---|
| $O$ | $a^{5/2}$ | ordinary direction in the characteristic polynomial |
| $E$ | $a^{3/2}$ | corrected equation multiplying the output |
| $E$ with an additional $a$ | $a^{5/2}$ | ordinary multiplication |
| $C$ | $a^4$ | centered local pair on its one matching site |

These are the normalizations of
[Local readings §1](../overlap_adjoint_20261205/overlap_local_ward_readings_dec28.md).
The last follows by contracting the
actual two rows **at a single site**,
prior to their position sum. An
ordinary fine half pair has another
$a$. A different kind of pair involving
only one local slot is counted in
[Measurements](measurements.md).

**Lemma.** With bounded deterministic
site factors, including fixed powers
of $y$, for every $\epsilon>0$,
$$
 \begin{aligned}
 &\sum_{\boldsymbol v}
       a^{5u/2+3v/2+4c}\ \|\mu_{\boldsymbol v}\|_{\rm TV}\\
 &\hspace{15mm}\le
   C_\epsilon M^{\epsilon-5j/2-u/2-9v/17-2c}.                       \tag{3}
 \end{aligned}
$$
Here $v$ without boldface denotes the
integer count and $j$ counts the
*other* assigned output columns.
In particular one can choose the
bounded test of the graph and retained
history separately for every tuple.

For the proof combine (1) and Sites (2).
In logarithms to base $M$ let
$\theta=\log_M R_i\ge0$. The exponents
per variable are bounded by
$$
 \begin{array}{c|l}
 O & 2+2\theta-5/2-(17/5)\theta\le-1/2,\\
 E & 2+2\theta-3/2-\max(5/2,(17/5)\theta)\le-9/17,\\
 C & 2+2\theta-4-(14/5)\theta\le-2 .
 \end{array}                                                       \tag{4}
$$
For $E$ the maximum of the cost occurs
at $\theta=25/34$. Thus the short-range
outer column and the long-range signed
one-site integration are both used.
The polynomially many radii and arrows
fit the extra power in (3). Use a
smaller loss first in Sites. This proves
the claim, including repeated sites
or repeated stencils with different
spin components.

For comparison, for a single $O$ with
only a fixed center, summing
$C R^4 a^{5/2}R^{-17/5}$ over dyadic
shells gives $C M^{-19/10}$ up to
arbitrarily small losses and the
number of centers. For two $O$ at
the **same** free site, the available
count is $C M^4$ and the two weights
are $a^5$. There need be no decay
from distance for that pair. This is
why (3) uses the worst joint exponent.

## 3. Order of this assertion

The $L$-product in $\mu_{\boldsymbol v}$
is a signed coefficient, with all its
contact terms. Estimates (1)–(4)
apply **outside** that integral, before
summing any of these measured sites.
This use is different from bounding
the integral of the modulus of an
already summed local direction in
[Local columns (1)](../overlap_adjoint_20261205/overlap_breaking_multiple_columns_dec28.md).
Both the one-site release and the near
cycle count are necessary in the present
argument. For $E$, for example, the
pointwise column cost $a^{5/2}$ alone
would cost order one for a free site
after multiplying by $a^{3/2}$ and
summing $O(M^4)$ choices.
