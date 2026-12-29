# Conditioning on the resolved physical gauge graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

## 1. Space and assumptions

Keep the massless adjoint SU(2) Majorana half-overlap,
smooth positive-type collar times the Wilson factor, fixed
orientation, positive fermion exponent, antiperiodic spin
in all four directions, periodic gauge links, zero angle
and trivial imposed center. Use all saturations and the
original vacuum division. Assume the same inputs as
[Pivot §1](../overlap_e12_weak_graph_derivative_20261229/pivot.md)
and [Schedule §§1–5](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
including the choices of coupling, plateau, reference and
energy. These include the estimates of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
Retain the ordered substitutions of Proposition 118.6
and Lemma 118.7, pp. 954–955. In particular keep the
raw first tree, smooth clipping and fixed repaired
output in the first step used in Pivot. No replacement
of that step by a smooth globally defined predictor
is assumed.

Use $a=a_N$ and $y=x_N=x+(11/(3\pi^2))\log(a_0/a)$.
First fix the selected period $d$, a sufficiently late
retained level $t$, and the finite physical graph $W_0$.
Use its **resolved coordinates** of
[Transfer §1](../overlap_e12_weak_graph_derivative_20261229/transfer.md).
They consist of $m$ long products $w$ and $h$ short
products $z$ on $G=\mathrm{SU}(2)$, where $m,h$ are
fixed for this proof. Work on stabilized geometry with
the original rounding and orientations. Include each
nonempty common interval just once and use the original
composition map for repeats, inverse traversals and ties.
A test on the named graph will be pulled back by this
map. All group measures below use probability Haar.

In these coordinates the comparison graph law is
$$
                           dw\,dz .                                \tag{1}
$$
Indeed each long coordinate has a private bond used once
by that coordinate. It can be chosen away from the other
coordinates, by Transfer §3. Choose disjoint such bonds.
Each short coordinate has a bond private among the short
coordinates. Under the product Haar law integrate the
long private bonds first and then the short ones, with
all other links fixed. At each step the new variable
is a left and right translate of the selected link or
its inverse. This proves (1) even if the short bonds
occur in some long products. The map back to the named
graph can have a singular image in the space treating
all repetitions as independent variables.

Take $A$ to consist of any retained lower history and
its discrete data, with the output a finite-dimensional
normed space at the fixed level. A measure on $(w,z,A)$
will have values in that space. The norm in $A$ is
variation including all its edges and choices, with
the stated coefficient norm. Equivalently work with
the Banach space of finite vector measures on $A$.
A $C^r$ **density** $p$ means
$$
                       d\mu=dw\,dz\,p(w,z;dA)
$$
with mixed derivatives through order $r$ continuous in
that variation norm. We use invariant derivatives in
any coordinate, with fixed unit frames. The $C^r$ norm
is the maximum of the supremum norms, including order
zero. When $A$ is absent use the ordinary coefficient
norm. This definition directly tests joint Borel
functions after integration. It does not require the
existence of a derivative of an arbitrarily selected
conditional probability at each $A$.

## 2. A class of actual coefficients

We use the following explicit sufficient conditions.
The external graph test, including any dependence of
deterministic row choices on the graph, is held out
until after the estimate. At fixed degree start with
the microscopic measures
$$
  d\rho_{I,t}=\mathcal Z^{-1}T_{I,t}\,d\mu_{\rm hist}
$$
of [Variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md),
with a bounded number of specified original centered
letters $I$ and full output at $t$. This use of
$\mu_{\rm hist}$ includes the original gauge factor
and the conditional probability kernels, with the
Majorana coefficients in $T_{I,t}$.

1. Expand in terms with total absolute numerical
   cost at most $C a^{-B}$. Include bounded contractions,
   sums of site and path assignments, bounded-degree
   fixed stencils and first-step windows as in
   Transfer §2. At fixed first output, trees and later
   data they are independent of the private stretches
   used below. The output ket itself is never frozen.
   One can multiply by the bounded path factors of
   Transfer. On the selected private subinterval of a
   long product each affected path traverses the whole
   subinterval in one direction or the other, with
   uniformly bounded total multiplicity. Thus its
   dependence there belongs to polynomials of degree
   at most $b$ in the entries of the adjoint of the
   interval product. Use a common finite $b$. Fixed
   smooth invariant stencils at shrinking physical
   width are avoided on the stretch as in Transfer.
   Polynomial cost in this item always means at
   fixed $t,d$, degree, graph, data bounds and any
   earlier event levels.
2. Allow also a fixed number of entries of $D,1-D$
   and their fixed-order link derivatives, the
   massless half-overlap kernels on the original gauge
   field. For the long replacement truncate them at
   range $O(y^2)$ with error $C e^{-c y^2}$ per
   entry, retaining their clipped suprema, and avoid
   the indicated windows. See [Kernels](kernels.md).
   In a differentiation estimate use the exact
   kernels. One may include a bounded number of
   differentiated bare faces with the weights kept
   together, as specified there.
3. One marked local coefficient can instead be bounded
   by the invariant majorant $k$ of
   [Differential §§1–2](../overlap_adjoint_20261205/overlap_local_differential_dec29.md),
   with $\|k\|_{7/4}\le C(1+y)^B$ on its fixed stencil
   in product Haar. We use just the following two
   facts. Truncation to $k\le T$ costs at most $T$
   in the expansion of item 1 and preserves the
   fixed-window property. The untruncated difference
   has variation at most $C a^{-B}T^{-1/6}$ for
   $T\ge1$, enlarging $B$. The latter follows from
   [Singleton (1), §3](../overlap_adjoint_20261205/overlap_local_singleton_dec29.md)
   since $\|k\mathbf1_{k>T}\|_{3/2}
   \le T^{-1/6}\|k\|_{7/4}^{7/6}$.
   Use the same truncation on any corresponding
   vacuum number. This item is optional.
4. At each off-grid endpoint chosen for a short
   coordinate, rotation of the **summed** measure
   has the orbit property of Transfer §4, namely
   it is a polynomial of uniformly bounded degree
   in the entries of the adjoint rotation with
   measure coefficients. A fixed finite-dimensional
   span of smooth matrix coefficients is enough.
   The orbit requirement is on the full measure
   before the external test. The replacement in
   item 2 need not be covariant term by term.
   Rotations at these endpoints fix the lower
   history and the output. They act freely by left
   or right translation on the respective short
   coordinate and at ends of the long coordinates.
   There is one such endpoint per short coordinate,
   meeting no other short coordinate. Use Transfer §1.

Apply linear operations at later fixed levels on
coefficients, with the same lower variables and no
new dependence on a private stretch. Test profiles and
assignments can have arbitrary signs. The proof will
use the absolute numerical expansion only to pay an
error smaller than every power of $a$. Leading bounds
will involve the norm of the **sum**.

## 3. Statement

For the above class there is a fixed finite-dimensional
space $V$ of smooth functions on $G^{m+h}$ and a fixed
bounded projection $\Pi$ onto a finite set of matrix
coefficients containing $V$, such that for every fixed
$r\ge0$ and all sufficiently late cutoffs the measure
has a $C^r$ density with
$$
 \boxed{\begin{aligned}
 \|p_N-\Pi p_N\|_{C^r}&\le C_r e^{-c_r y^{3/2}},\\
 \|p_N\|_{C^r}&\le C_{r,V}\|\mu_N\|_{\rm TV}
                             + C_r e^{-c_r y^{3/2}}.
 \end{aligned}}                                                     \tag{2}
$$
For the second inequality one can take a union of
the representation lists for a fixed finite number
of coefficient families. The leading constant involves
the graph and the representation bounds, independent
of $t$ and of the dimension of the retained output
when those bounds are uniform. The error constants
and onsets can still depend on $t,d$. The conclusion
means each fixed finite number of derivatives at
sufficiently large $N$. It does not assert that all
orders at one cutoff are smooth.

In particular a small norm in variation on the graph
and $A$ upgrades to the same estimate uniformly over
the resolved graph with variation in $A$, up to this
error. In general such an implication is false for
small signed measures. Here one needs both the
small frequency error of [Passage](passage.md) and
the separate large frequency estimate from
[Pivots](pivots.md). [Inversion](inversion.md) proves
(2), including the endpoint issue and the case of
no long coordinates. [Conditioning](conditioning.md)
uses the actual vacuum density and a single conditional
ratio. The tests and derivative order remain fixed
when passing to the schedules.
