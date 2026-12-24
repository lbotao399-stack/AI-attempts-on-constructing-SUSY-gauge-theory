# Simultaneous local gauge observations in the physical current expansion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [collision (1)–(11)](overlap_division_collision_dec24.md)
and [scalar (1)–(7)](overlap_division_scalar_dec24.md)
through **ff7658a50d5ed36f3ac561e1e04a08c1f99fd522**.
The spatial weight here is one microscopic cell
volume. We determine the entire contribution of
these additional labels, including their products
with corrected current pairs. In particular the
calculation distinguishes a smooth gauge reading
from a curvature field rescaled by inverse powers
of the spacing.

## 1. Class and bare step

At each added commuting label use the scalar
$$
    Y_j=a_N^4\sum_{\substack{o\\\mathrm{microscopic\ sites}}}
                     f_j(a_No)\,Y_{j,o}(U).                         \tag{1}
$$
The profiles are supported in a common fixed
compact box $B$ and have modulus at most one.
Lipschitz bounds
on these extra profiles are unnecessary.
The coefficient is gauge invariant, has uniformly
fixed stencil radius about $o$ and is bounded
by $P_N=C(1+x_N)^C$, including the six good-chart
derivatives of [startup §1](overlap_occupied_startup_dec24.md).
Use this bound in value on the remaining fields.
The argument also applies to fixed finite linear
combinations in this class. For example it covers
traces of fixed lattice loops and products of
clover components paired in color with any fixed
number of factors $1/g$. Use the logarithmic
bound on the bare coupling from
[trajectory (8)–(9)](overlap_occupied_trajectory_dec24.md).
There is no assumption that $Y_{j,o}$ has the
same value on different sites.

In the microscopic exponent extract the constant
$Y_{j,o}(1)$ with its coefficient in (1).
On a good stencil the difference from this
constant has scalar value zero at identity.
On a failed stencil use the difference in value
with the actual failed test. This last term can
be placed in the exceptional packing of startup
(1). Here are details for unrestricted degree.
At each site split the exponential into its
constant, good and failed factors. Expand each
failed factor as one plus its positive-degree
increment. Its absolute norm with the label
radii of collision (1) is bounded by
$\exp(2 P_N a_N^4 r L^{\alpha N})-1$.
Use the support consisting of the whole
stencil with its incident tests. A selected
failed factor meets a supplying flag. Join it
to all intersecting packing entries and join
intersecting selected failed factors. If an
entry in the result carries flags $J$, require
the union of the old assigned sets in it to
be $J$ and use the old disjointness and tests.
This recovers each original choice exactly once
by its connected classes. Factors meeting a
flag are in its fixed neighborhood, so their
hard tests are fixed.

For the bounds one can give the gauge variables
a further common multiplier making
$P_N a_N^4 r L^{\alpha N}$ a small constant.
A hit on these stencils then has small absolute
sum, independently of the number of labels,
since there are boundedly many possible roots.
Use the rooted tree bound of [local §2](overlap_division_local_dec24.md)
with a fixed spare cover exponent on the
original packing. More directly, for each
supplying entry charge at most a fixed number
of possible stencil roots per flag. Sums of
selected subsets there cost an exponential of
a constant times the flag count. To sum merged
entries, a stencil can meet a new packing entry
at bounded distance. For a packing support of
cover $n$ there are at most $C(1+b_N)^4 n$
possible such meeting sites. These powers in
the tree sum are paid by the per-entry
$e^{-cS_{x_N}^2}$ of startup (2), with one
spare exponential in $n$ for child orderings.
For connections through several selected
stencils alone their adjacency degree is
bounded and the same small constant suffices.
Alternatively assign each selected stencil
to its first failed site. The responsible
entries then have enlarged supports with
bounded increase per assigned flag. Distinct
entries joined in a class meet on these
enlargements and the same tree bound applies.
Keep sufficient per-flag reserve for any
simultaneous raw clover complements in
[insertions §2](overlap_division_insertions_dec24.md).
Undoing the multiplier on a term containing
at least one gauge label gives the initial
bound $C P_N a_N^4 r L^{\alpha N}$ at an
assigned root. The support moment and
positions of the added profiles are controlled
by including their stencils as in connected §1.
For sparse values on these stencils one may
use the operator norm on all bounded values
in their cells.

## 2. Effect on the arrays and the scalar

Use the **same** current and pair counterterms
as without these labels. With the latter
microscopic exponent multiplied by the
exponential of (1) on the added variables,
let $E_s$ be the part of the nonscalar output
carrying at least one added label. Subtracting
the result at zero gauge sources gives exactly
this part. In computing the initial product
one may keep the raw single and pair stencils
external to the new gauge packing until the
first integration, as in connected §3. Thus
no term is formed twice.

Use the budget of collision (1) over all labels.
The absolute product estimate of connected (3)
with one required occurrence, summing the
geometric derivative for
$p_s(|G_{s+1}|_{s+1}+|E_{s+1}|_{s+1})\le1/4$,
gives
$$
 \begin{aligned}
 |E_s|_s+|\Delta W_s|_s
 &\le \left\{ C L^{1-\alpha}
           +C p_s (|G_{s+1}|_{s+1}+|E_{s+1}|_{s+1})\right\}
                                      |E_{s+1}|_{s+1},\\
 |E_s|_s+|\Delta W_s|_s
 &\le C' P_N r L^{-(4-\alpha)s-(29/10)(N-s)} .                       \tag{2}
 \end{aligned}
$$
Here $\Delta W_s$ is the scalar increment
carrying gauge labels. For the second line at
$N$ use just the initial nonscalar estimate.
To verify it, the first multiplier can be
taken at most $L^{7/10}$ after increasing $L$
for fixed constants. The claimed envelope
at $s+1$ then maps into the one at $s$,
since $4-\alpha-29/10=7/10$. Its product
with $p_s$ is uniformly $O(r)$ by collision
(2) and the polynomial bound on $P_N$.
Take $r$ smaller to ensure the stated
smallness inductively. In the linear estimate
one uses no constant-test gain on these
entries, regardless of field parity. Thus
the bounded-profile norm suffices here.

There is **no scalar subtraction of degree
two or higher involving a gauge label**.
The contribution of these scalar entries
in the physical norm of scalar §3 is bounded
at level $s$ by
$$
 \begin{aligned}
 C_B P_N r\, a_s^{-4} L^{-2\alpha s}
                    L^{-(4-\alpha)s-(29/10)(N-s)}
     &\le C'_B P_N r L^{-\alpha s-(29/10)(N-s)} .                   \tag{3}
 \end{aligned}
$$
Indeed the label set contains at least two
tags, so one gains $L^{-2\alpha s}$ when
returning to physical radii. Count roots at
each cover as in scalar §3, using the gauge
profile itself for the support restriction.
One may take the extra power of $r$ on
degree at least two by first proving the
bound at one fixed larger allowed radius
and then reducing all radii. Summing (3)
over $0\le s<N$ costs at most
$C_B P_N r L^{-\alpha N}$, including all
products with a counterterm in collision (9).

## 3. The degree-one term in physical units

Let $m_j=\mathcal Z^{-1}\int Y_j p_0\,d\mu$
be the original normalized one-point value,
using the notation of [joint (2)–(3)](overlap_division_joint_dec24.md).
This exists by the boundedness at fixed
cutoff and the integrated vacuum bound. For
the additional commuting variables $\zeta_j$
use the linear centering
$$
                 \exp\left(-\sum_{\substack{j\\
                         \mathrm{gauge\ labels}}}\zeta_j m_j\right).
                                                                         \tag{4}
$$
It is a local identity subtraction at each
site by (1). If $|Y_{j,o}|\le C$ uniformly,
then $|m_j|\le C'_B$ by nonnegativity of
the empty density on every field. In this
case one may restore the full uncentered
functional with a bounded factor. For the
polynomially growing class (4) specifies the
centered observation.

To see what (4) leaves, remove the gauge
scalars temporarily and integrate the
terminal arrays with the current and pair
scalars of scalar (5). Divide by $\mathcal Z$
with the common unmarked scalar restored.
Call this functional $F$ and its restriction
at $\zeta=0$ by $F_0$. It has constant
coefficient one. The same norm bound as
scalar (7) and (2) give
$$
   \|F-F_0\|_{\rm phys}
       \le e^{C_B(1+V_0)} V_0 P_N r L^{-(29/10)N}.                   \tag{5}
$$
In the exponential series distinguish an
entry of $E_0$, summing all other choices
at the unrestricted bound. For the packing
use the sum over the chosen entry and the
absolute bound on the other entries.
The one required entry costs $C V_0 |E_0|_0$
in both estimates. This proves (5).
The gauge scalars here include the initial
constant removed in §1.

Write $A$ for the sum of all gauge scalar
increments before (4), including that
constant. The coefficient of one gauge
source in $e^A F$ with no other labels
is precisely $m_j$, since at zero current
and pair sources the physical integral has
only the inserted observable (1). Therefore
$$
    \left[A-\sum_{\substack{j\\\mathrm{gauge\ labels}}}
                  \zeta_j m_j\right]_1=-[F-F_0]_1 .
$$
This identity controls the entire linear
centering even when the uncentered mean is
large. In degrees at least two use (3).
The exterior norm is submultiplicative, so
$\|e^U-1\|\le\|U\|e^{\|U\|}$ for a scalar
increment $U$. Using (3),(5) and scalar (7)
gives the following bound for the full
centered integral:
$$
 \boxed{\displaystyle
 \left\|\exp\left(A-\sum_{\substack{j\\\mathrm{gauge\ labels}}}
                 \zeta_j m_j\right)F-F_0\right\|_{\rm phys}
                           \le C_B r L^{-N/5}.}                    \tag{6}
$$
For example require
$e^{C_*(1+V_0)}(1+V_0)P_N\le L^{N/10}$
with $C_*$ large enough for (5), scalar (7)
and their products. Use the period-dependent
onsets of [profiles (1)](overlap_division_profiles_dec24.md),
increasing them for these fixed constants.
This pays the volume dependence in the
**difference**, leaving at least $3N/10$
in the exponent before taking the weaker
bound in (6). The same estimates work with
a fixed constant on each remaining period.
The fixed reference $x_*$ and the selection
of the bare parameter do not change.

Thus at this scale the centered local gauge
averages decouple in the joint integral, and
bounded uncentered ones multiply its leading
part by their actual one-point exponential.
An unsmeared loop of fixed physical size,
a curvature product carrying negative powers
of $a_N$ in its density, and the dependence
of a measured tree row on all its links
are outside (1). No conclusion for the
volume dependence of $F_0$ follows from (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
