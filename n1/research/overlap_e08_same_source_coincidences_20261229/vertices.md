# Absolute assignment bounds on the graph that is actually read

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. How many vertices are read

Use [Measurements (2)](measurements.md)
and optionally [Clover (2)](clover.md).
In particular $\lambda$ keeps **each**
site of a mixed entry or a birth,
including its two widths, roots and
branch of each finite superposition.
A mixed entry keeps its color contraction
at that site. Use a deterministic list
of graph observations $W_*$ obtained
from $W$. Let $P$ be a set of fine
vertices such that all these observations
are fixed by the independent vertex
rotations outside $P$. It suffices to
include the two endpoints of each open
path that is read. Its internal vertices
can be omitted even when a different
path meets it there. Likewise one need
not count any vertex used only in
traces of closed paths. Enlarge $P$ by
the endpoints of any fixed extra straight
connectors and clover comparisons.
In particular the fixed graph $W_0$
of [Schedule §1](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
requires only a bounded number. Write
$$
          R=1+\log(1+|P|).
$$
Let $m$ be the number of **nested**
fermion occurrences, counting either
type of half power, with the budgets
of [Family (3)](../overlap_adjoint_20261205/overlap_mixed_family_dec25.md).
One may take the maximum such number
over the boundedly many superpositions.
Denote pushforward to this reading by
a star, keeping the history unchanged.
Then
$$
     \boxed{\displaystyle
       \sum_\lambda\|\mu_{\lambda,*}\|_{\rm TV}
                         \le C R^{m/2}.}                           \tag{1}
$$
Here $C$ can depend on degree, fixed
data and $d$, but not on $N$, the
number of nested widths, $P$, or the
choices of these observations with the
stated invariance. The finite group
actions used below require just the
invariance under the three half turns
in the adjoint. In particular one
may keep **all** Borel observables
of $W$ invariant under these rotations
outside $P$.

A second statement is useful before
projection. For arbitrary deterministic
numbers $|\theta_\lambda|\le1$, with no
factorization or consistency conditions,
$$
     \left\|\sum_\lambda\theta_\lambda\mu_\lambda
                             \right\|_{\rm TV}\le C .              \tag{2}
$$
Here the norm uses **all of $W$**.
More generally allow separate bounded
multipliers $\theta_\lambda(W)$ invariant
under the rotations off $P$. The bound
is then $C R^{m/2}$, before testing
the sum with an arbitrary common
function of $W$. A further bounded common factor,
possibly depending on the non-nested
assignments, can be taken outside
each nested sum, at cost of its
supremum. Any
finite change of suppressed constants
for components or prescribed fixed
directions is understood in (1)–(2).

## 2. The cost of one endpoint

Write $h_k=3^k$ in bonds and $C_{k,X}$
for the ternary cell of side $h_k$
and root $X$. On fine sites $v$ put
$$
        e_{k,X}(v)=h_k^{-2}\mathbf1_{C_{k,X}}(v).
$$
Each vector has counting norm one,
and at fixed width they are orthonormal.
By [Profiles (2)](../overlap_adjoint_20261205/overlap_division_profiles_dec24.md)
the site envelope for a nested row without
the common half power is
$w_{k,X}e_{k,X}$ with $w_{k,X}\ge0$,
$\sum w_{k,X}^2\le 1$ after normalization.
The profile suprema are included.
The constant-cell convention has
$w_{k,X}=(ah_k)^2|f_k(X)|$.

Keep the roots in a set $S$ of size
at most $p$, $p\ge1$. For a level
difference $j\ge0$ the matrix between
the two orthonormal groups has entries
either zero or $9^{-j}$. Each smaller
cell has at most one larger parent
and each parent uses at most
$\min(p,81^j)$ smaller cells at that
level. Its operator norm is thus at
most
$$
              d_j=\min(1,\sqrt p\,9^{-j}) .
$$
Indeed the columns indexed by distinct
parents are orthogonal, with squared
norm equal to the child count times
$81^{-j}$. Cauchy–Schwarz in the two
levels followed by that in the level
index gives
$$
 \begin{aligned}
 \left\|\sum_{k,X\in S}w_{k,X}e_{k,X}\right\|_2^2
 &\le \Big(1+2\sum_{j\ge1}d_j\Big)
        \sum_{k,X\in S} w_{k,X}^2\\
 &\le C(1+\log p)\sum_{k,X\in S} w_{k,X}^2 .                      \tag{3}
 \end{aligned}
$$
Here and below only the root index
is restricted to $S$. For the last
line split at $\lceil\log_{81}p\rceil$
and use the geometric series of ratio
$1/9$. For one prescribed root $X$
the parenthesis is exactly $5/4$ for
the infinite majorant. In that case
write $a_i(X)^2=\sum_k w_{i,k,X}^2$
for occurrence $i$. This proves the
root cost $\sqrt{5/4}\,a_i(X)$.
For a singleton summed over $P$ we
can instead pay $C\sqrt R$ regardless
of the total number of widths. Use
zero if there are no choices.

## 3. Absolute summation after the rotations

First expand the finitely many matchings.
In the comparison every nested end
occurs in a nested pair. All crossed
extra entries are zero by
[Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md).
By [Joint (2)](../overlap_adjoint_20261205/overlap_division_joint_dec24.md)
the mixed half powers cancel and at a
birth the sum of the nonnegative extra
weights is $a(\min(h,h')-1)/2\le C_d$,
even when keeping each birth index in
the norm. At fixed roots and sites the
connector transforms by the independent
adjoints at its two roots. In particular
the fine-site rotation cancels in the
middle. This statement uses the very
same links when both paths make common
descents. The fixed spin transitions
have modulus one.

Other factors can be bounded by an
absolutely summable envelope of cost
$C$. Indeed the additional fixed tree
grids and rays use bounded counting
norms, hence counting Cauchy–Schwarz
for each remaining matched site.
The scalar means for pairs of local
columns are uniformly bounded **after**
the displayed site factors are removed,
by Table §4 and Cauchy–Schwarz for the
sixteen column moments. Their weights
are bounded by $C a^4$ on a fixed
physical box. The same holds for Clover
(1) by Pairs (6) there. Gauge stencils
are singlets with the absolute weight
bound of [Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md).
Small means satisfy the same bound.
The nonzero comparison connectors of
these other factors have only the
fixed endpoints included in $P$.
They are invariant outside $P$ even
when some links are used by nested
paths. One may also fix these other
assignments first and enlarge $P$ by
a bounded number of endpoints for
that assignment.

For (1) take a nested root which is
used just once and lies outside $P$.
On the fine product Haar side rotate
at this vertex. The observation and
the other factors are invariant and
the one adjoint has mean zero. Explicitly
average the identity and the lifts of
the rotations by $\pi$ about each of
the three coordinate axes. The sum
of the four adjoint matrices is zero.
This proves that **the individual
projected measure vanishes**. It uses
no fixed-graph approximation or
cancellation with another assignment.

Partition the remaining nested ends by
equality of their root on the torus,
forgetting any lift. This is a bounded
number of partitions. Each class of
size one must be in $P$. Keep the root
of every class of size at least two
fixed for now. After the zero test take
absolute values, drop inequalities
between distinct classes, and let every
size-one root range independently in
$P$. At a matched pair sum its common
site and the two widths. This costs
at most a constant times the inner
product of the two nonnegative sums
in (3), one for each permitted root
set. In particular the two ends cost
their separate norms in (3), even if
their roots coincide. Restrictions
on coincident sites of *different*
pairs can equally be dropped for
this bound. Multiply these estimates
over pairs. For a class $D$ of size
at least two use
$$
          \sum_X\prod_{i\in D} a_i(X)
                       \le \prod_{i\in D}\|a_i\|_2 .
$$
This is Cauchy–Schwarz on two of its
factors and the sup bound on the
others. This proves (1).

For (2), before the common pushforward
take the second Haar moment of the
sum of weighted comparison densities.
Expand a term and a conjugate term.
The same rotation test applies to the
**doubled** list off $P$, since the
two multipliers are invariant there.
Everything in the preceding argument
then gives $C R^m$ for the second
moment. For deterministic multipliers
use only the fixed endpoints of the
other factors. The $L^1$ estimate by
the square root proves (2). This
also works at any fixed value of the
history in an integral against the
variation of a physical coefficient.
No modulus of an individual full-graph
connector was taken before the rotation
test on the doubled list.

## 4. The dependence on the observation is real

Consider one mixed pair, on a ternary
subbox of side $D$ in fine bonds,
anchored on the grid. Use $b$ consecutive
nested widths in that box, the largest
$D$, with physical width $aD\le1$ and
within the allowed fixed data. Include
all graph products at the smallest
of those widths. One can first fix $b$
and choose $D$ to have a fixed allowed
physical size. Or let $b$ grow with
$N$ while this finest chosen grid is
still available in $W$.
At every used root take
$$
              w_{k,X}=(h_k/D)^2/\sqrt b .
$$
There are $(D/h_k)^4$ cells at width
$h_k$, so the square budget is one
for each row. Use constant bounded
polarizations on the input columns
in Profiles (2), without birth noise.
Choose spin components with nonzero
mixed pairing and the same unit color
axis. At every fine site the absolute
weight per width pair is $D^{-4}/b$
times the fixed spin magnitude.

The connector of a mixed entry is
measurable on the stated graph because
the common tail cancels below the
smaller width. For equal corners its
color coefficient has modulus one.
For different corners the signed
adjoint entry has mean square $1/3$
by an independent Haar rotation at
one endpoint. Its absolute mean is
at least this large since its modulus
is at most one. Thus after projection
the **sum of variations** is at least
$c b$ by adding the $D^4 b^2$ site
and width choices. The number of read
endpoints needed is at most $C81^b$
using the graph on the subbox.
This proves that the logarithmic cost
in (1) for a pair cannot in general be
replaced by a uniform constant on
growing observations. With a fixed
number of pairs one may repeat this
test on disjoint smaller ternary boxes
with disjoint fine edges, retaining
that particular matching. Product
Haar gives the product lower bound.

This example concerns separately
tested assignments on a growing graph.
It does not obstruct (2) or the
uniform bound of (1) on the actual
fixed graph. The comparison **error**
in Measurements is an absolute sum
even on the larger graph.
