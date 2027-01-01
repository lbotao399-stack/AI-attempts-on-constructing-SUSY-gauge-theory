# Local current bounds uniform in the physical period

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless setup and the two
histories of [Fixed period](fixed-period.md). Take the cutoff
limit first. We keep the same order of limits even in estimates
of small separated pairs.

## 1. Claim

The constants in Fixed period §1 on fixed compact sets can
be taken independent of the period **after** the cutoff limit.
For tensor products of translated unit-box tests the constants
are also independent of all the translations, using the lifted
spin conventions. After selection of periods we obtain a common
hierarchy of tempered, translation invariant, coordinate
reflection positive distributions on four-space. This includes
the original current directions, with the entire comparison
matrix and its inverse bounded in the selected limits. For
the scaled probes of Fixed period §4, with fixed scaled support
and separation, the cutoff limit satisfies
\[
 \left|\omega_d^{\rm c}(1,2)-w_{12,d}\right|
       \le p_q M_{0,q}^{-29/10},\qquad
 p_q=\exp(C(1+\log\log x_q)^3).                                     \tag{1}
\]
Here $w_{12,d}$ is the selected joint scalar in field order,
and $q$ is sufficiently large. The same estimate holds in
each prescription, with its own scale data. This retains the
full terminal exponent of Fixed period (3) on removing its
period cost. We give the details of the radius choice below,
since unused powers in the local estimates are significant
in estimates on rescaled current tests.

## 2. A filled torus

Work before scalar translation averaging. Let $d=3^i$,
$\ell=3^k/2^u$ with $1\le u\le5$ and $k\le i$, and use
$M=d/\ell$ cells per direction. We need only sufficiently
large fixed $\ell$. Place all faces at half-odd multiples
of the terminal spacing. Such a grid is common to the two
prescriptions if we use the coarser terminal spacing for
the offsets, since every ratio is odd. The marked regions
stay a fixed distance $\delta_0>0$ from the faces.
Use at most $p$ labels of dimension at most $\Delta$ per
cell and unit field and profile norms of Fixed period §1.
Allow arbitrary contacts inside. The product on this
configuration factors into the separate starting expressions
for each cell by the locality proved in Fixed period §3.
Thus only the reading thresholds for one cell are needed,
even when $M$ increases. The labels at different positions
in the list are distinct even for equal fields.

For $B_l=M_{0,l}$ take
\[
 \delta=1/(40p),\qquad \kappa=(\Delta-4)_++4\delta,\qquad
 \rho_l=r B_{\max(l,l_0)}^{-\kappa} .
\]
Use the two rooted bounds of [Physical step §6](physical-step.md)
with cover exponent two. At each root **sum** before the
supremum, using weight $\rho_l^{|I|}$ on a subset $I$.
Call the resulting array costs $g_l,h_l$ according as $I$
meets one or several cells. In this note $h_l$ is unrelated
to the slot weight. The counts and estimates will be made
on the actual packing as well as on the regular arrays.

A surviving cell at cover $n$ has an argument within
$C(1+n)b_l a_l$ of the root, with the same bound on the
point of a diagonal derivative. Thus there are at most
$C_\ell(1+n)^4$ choices including periodic copies. A spare
unit of cover pays the count, and there are at most
$2^p-1$ choices within the cell. The extra unit is used
at the **output** of the last step, applying the same
induction to inputs at exponent two, with the stencil
bounded at the higher exponent. This is allowed by
Physical step §§1, 6 and the finite cover reserves in
[Limits §3](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md).
Use Fixed period (2) with $\epsilon=\delta$. Consequently
\[
             g_l\le C r B_l^{-2\delta}.                             \tag{2}
\]
Indeed $w_I-4+\delta-\kappa|I|\le-3\delta$.
This also bounds the startup by the raw fixed-stencil
argument, which charges a flag only the bounded number
of incident anchors and labels at its location.

If $I$ meets $m\ge2$ cells its complete read needs at
least $c(m-1) B_l^{19/20}$ covering balls for $l\ge l_0$,
with a sufficiently late fixed $l_0$. To see this choose a
point from the participating support in each such cell.
Projected descendants change the points by $O(a_l)$.
A traversal of a spanning tree on the cover, with the
incident positions included, costs $C n b_l a_l$ and
visits the chosen positions to within $C b_l a_l$.
Consecutive first visits cost at least $\delta_0$ for
large $l$. Use $b_l\le C B_l^{1/20}$. This also works
on the torus and on the enlarged records for the actual
masked tests. No starting term and no diagonal subtraction
meets distinct cells.

Here is the resulting recursion with two spare cover units.
Write $L=L_{l+1}$ and $P_l$ for a scale polynomial of
Physical step. For $P_l(g_{l+1}+h_{l+1})\le1/2$,
\[
 h_l\le\sup_{m\ge2}
 \left(L^{2\kappa p(m-1)} e^{-2c(m-1) B_l^{19/20}}\right)
 \left(A_l h_{l+1}+2P_l(g_{l+1}+h_{l+1})^2\right).                 \tag{3}
\]
We allow a scale polynomial $A_l$ even for the linear
estimate, so this bound also covers the step scalar
before any support gain on its coefficient. A linear
term preserves its label set. For higher orders take
independent positive sums on the incident marked vertices
after the raw flag charge. In the rooted positive sum of
Physical step §6 the total rescaled marked cost is now
the inside sum over subsets. Equivalently color each
vertex by its actual subset before the exponential
divisor, drop the exclusion of repeated labels in the
upper bound, and sum orders $k'\ge2$ with coefficient
$P_l^{k'-1}$. No additional factorial or sum over cells
follows that evaluation. The ratio of radii costs at
most $L^{\kappa p m}$, giving (3). Previously extracted
scalars pass outside this estimate.
Choose $l_0$ so that for all $l\ge l_0$
\[
  2\kappa p\log B_{l+1}+\log(8(1+A_l))
         \le c B_l^{19/20},\qquad
  e^{-c B_l^{19/20}}\le B_l^{-2\delta}.                            \tag{4}
\]
The scales permit this by the subpower bounds used in
[Reflection rate §3](reflection-rate.md).
Then $h_l\le C r e^{-c B_l^{19/20}}$ for $l\ge l_0$.
In fact the input starts with $h_N=0$ and in the induction
$P_l(g_{l+1}+h_{l+1})\le C' r$ since $P_l\le C_\delta B_l^\delta$.
Choose $r$ small enough to have this product at most $1/4$.
The last parenthesis of (3) is at most $Cr(A_l+1)$
with $C$ large enough for (2). The first is at most
$e^{-c B_l^{19/20}}/(8(1+A_l))$. The proof still works
if we go directly from $\rho_{l+1}$ to $\rho_0$ at any
one output, since the radius price per $m-1$ is at most
$B_{l+1}^{2\kappa p}$. At the finitely many earlier levels
use no gain and no radius change. Decreasing $r$ finitely
many times gives $h_l\le C_{l_0} r$ there, with the same
statement for multiple-cell scalar increments. All choices
are independent of the number of cells.

Evaluate at the **fixed** radius $\rho_0$. The total cost
of scalar terms joining cells is at most
\[
 C(d/a_0)^4\left(\sum_{l<l_0}B_l^4+
                  \sum_{l\ge l_0}B_l^4 e^{-c B_l^{19/20}}\right)
             \le C' d^4 .
\]
For a subset in just one cell the unaveraged subtraction
in Fixed period §3 is used before this sum. Its scalar
remainder costs $C_\ell B_l^{-9/10}$ for each cell, by the
root count there restricted to the fixed enlarged support.
For example at cover $n$ the possible lifts of contributing
roots lie in a box of side at most
$C(\ell+(1+n)b_l a_l)$, which pays the count even across
a seam. Summing over the levels and the at most $2^p-1$
subsets gives a constant per cell. For all remaining
arrays at zero use (2)–(4) in the absolute exponential
and packing sums of Physical step §3. Divide by the one
physical vacuum with [Same vacuum (6)](same-vacuum.md).
The coefficient of all the labels costs at most
\[
        \rho_0^{-p M^4}\exp(C d^4+C' V_0)\le C_\ell^{M^4},
                 \qquad V_0=(d/a_0)^4 .                             \tag{5}
\]
This bound holds beyond the onset for $d$. The constants
can include all the signed orientations at the fixed weights.


## 3. One copy and translation of the scalar terms

Take the cutoff limit in (5) at each fixed $M$. Reflection
rate (1) gives positivity on every finite list required
for the following argument. Copies of a given word are
transported by reflections in cell faces, including reversal
of the field order. In absolute value there is a consistent
identification around the grid. Perpendicular interchanges
of spin lifts incur at most a central sign, inverse steps
cancel up to sign, and a full turn acts by the spin sign.
On an even circle a reflection changes index parity. The
only returns on one axis are therefore full-period moves.
We use words of definite parity and multilinearity.

Form slabs on one axis. By positive semidefiniteness the
squared absolute value of a configuration is at most the
product of the absolute values for the two configurations
obtained by reflecting a half into its complement. For a
fixed finite set of possible slab types, divide each type
by the $M$-th root of its constant-configuration value in
modulus plus a positive regulator, with the regulator
inside the root. A maximum exceeding one for normalized
assignments would have a maximizer with longest constant
run. If shorter than $M/2$, reflect the half starting with
this run across its initial face. If at least $M/2$, take
a half inside the run. Both resulting assignments are still
maximal by the product bound, and one has a longer run or
is constant, a contradiction. Let the regulator vanish.
Iterating in the other axes gives a power $1/M^4$ on the
filled value of each original cell. Thus for a fixed
number $a$ of nonempty cells with normalized tests,
\[
                        |\omega_d|\le C_\ell^a .                    \tag{6}
\]
The vacuum cells contribute one. In particular the proof
has not assumed factorization of regions in the physical
measure.

For a fixed compact set use one sufficiently large cell.
For up to $p$ translated unit boxes choose $\ell$ so large
that on each circle even the $\delta_0$-enlarged projected
intervals, further enlarged by a terminal spacing at both
ends, have total length below $\ell$. Thus some admissible
grid offset misses them all. Combine all tests in the same
cell into one list and use (6) with $a\le p$. For scalar
translation averaging allow an additional enlargement by
the terminal displacement cell. The finite polynomial
$P\log Z-\log Z$ at the continuum cutoff limit is bounded
coefficientwise by (6) and the partition expansion, with
the norm of each label occurring exactly once. Exponentiate
and multiply by $Z$. The resulting bounds hold also for
the translated prescription, whose positivity follows
from Reflection rate §4. The offset average of the log
on the full terminal cell is translation invariant since
the unaveraged log has that period under simultaneous
translation. At fixed physical period the microscopic
averages converge to this one by compactness of the orbit
as in Fixed period §3. Translation now moves a grid plane
to any coordinate plane, with the spin lift retained.

## 4. The two current frames

Take cells of side $3/2$ and the profiles of
[Pairs §1](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md)
with $q$ so large that the two supports in the chosen
cell have fixed positive margin from its faces. Here
the separation **inside** the cell shrinks with $q$.
We only use (3) across distinct cells.

At every fixed $d,q$ take a simultaneous cutoff limit
of the joint scalar numbers, the singleton bases and
the comparison matrices in Fixed period §4. Use the
unaveraged fields for the estimates. Positivity on the
separated tests of the **first** prescription follows
already from that of the second one. Indeed, at cutoff
the translated singletons agree by $U_{d,N}$ in Fixed
period (5). Returning to unaveraged singletons merely
adds scalar multiples of the identity, bounded at this
fixed $d,q$ by the subtracted translation difference
in Fixed period §3 (or the fixed-ratio version using
only the singleton estimate). To see the latter bound
directly on the first list, the unaveraged singleton
expectation after subtracting its full scalar is bounded
by the terminal rooted norm times $e^{C V_0}$ by Fixed
period §4. Its translation average is bounded on the
compact orbit for fixed $q$. The microscopic term is
translation covariant before subtraction. Thus their
difference bounds the required scalar. All subwords
are separated and $U_{d,N}$ is bounded with a bounded
inverse for that $d$. The scalars transform by physical
reversal on the common link planes since the unaveraged
prescription is equivariant on them. After selection
the change on these finite matrices is a congruence
including the identity. This argument needs no bound
on $U_{d,N}$ uniform in $d$ at this stage.

Test either a singleton or the two-field word minus
its joint scalar times the identity. In the exponential
this last change amounts to inserting minus the joint
scalar with both its labels in field order. In the
filled coefficient it cancels every within-cell scalar
exactly, since the singletons are already fully
subtracted. On copies under reflection take the actual
image of the ordered scalar. For a set of labels meeting
$m(I)$ cells introduce
\[
 \Omega_l(I)=r^{|I|}
 M_{\min(q,\max(l,l_0)),q}^{\sigma m(I)},\qquad \sigma=29/10 .
                                                                         \tag{7}
\]
The weight of a disjoint union is at most the product of
the weights. We will take $r$ depending on $q$ and use
a single $l_0$ for all $q>l_0$.

Let $P(q)=\exp(C_0(1+\log\log x_q)^3)$ be large enough
for the following estimates, increasing $C_0$ finitely
many times before choosing $r$. The one-cell inside sum
in (7) is bounded by
\[
        g_l\le r P(q)
          \begin{cases}1& l<q,\\
                 M_{q,l}^{-9/20}& l\ge q .
          \end{cases}                                                \tag{8}
\]
This uses the single-root estimates above $q$ and the
**sum** over roots below $q$ of Fixed period §4 with
one spare cover unit paying the possible cells. In the
fixed-ratio history only the single-child estimates with
two moments there are needed. On these pairs the linear
gain below $q$ cancels the entire weight in (7) with
a factor $1/2$ left in the recursion. For the joint
forcing its cost in that recursion includes
$L^\sigma M_{l+1,q}^{-\sigma}$, bounded by the stage
polynomial. This is the estimate preceding
[Pairs (5)](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md).

To verify that equality of the exponents in (7) and
Fixed period (3) is allowed, choose $P(q)$ also to bound
$P_l$ for $l<q$ and $P_l M_{q,l}^{-1/10}$ for $l\ge q$.
Indeed the finite stage degrees and logarithms of the
constants obey Step (3)–(4) of
[the increasing history](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md),
and $x_l=x_q+C\log M_{q,l}$ above $q$. Splitting
$\log\log x_l$ at $x_q$ bounds the extra exponential by
a constant times $M_{q,l}^{1/10}$. The fixed-ratio
polynomials have this bound as well. Set $r=c_1 P(q)^{-4}$
with $c_1>0$ small, so $r^{-1}$ is still of the allowed
$p_q$ form up to an increase of $C$. In (3) the change
of weight to $\Omega_l$ or directly to $\Omega_0$
costs at most $B_{l+1}^{2\sigma(m-1)}$. Impose (4) also
with $\kappa p$ replaced by $\sigma$. Then
\[
       h_l\le r e^{-c B_l^{19/20}}\qquad (l\ge l_0).
\]
In detail, under this bound at $l+1$, the nonlinear cost
$2P_l(g_{l+1}+h_{l+1})^2$ is at most $C r^2 P(q)^3\le r$,
including $l<q$ where (8) gives **no** decaying factor.
The linear cost is at most $A_l r$ and the input
smallness follows from the same estimates. This closes
the descending induction. Below $l_0$ all weights stay
fixed and the finitely many output costs are bounded by
$C r P(q)$ after decreasing $c_1$. This verifies the
endpoint without using a power of $M_{l,q}$ to pay for
the stage polynomial.
Only scalars visiting multiple cells remain. Their weighted
absolute sum is bounded by $C d^4$ as in §2, also with the
fixed-ratio denominator of [Same vacuum (2)](same-vacuum.md).
In each term of the filled coefficient every cell occurs at
least once among its arrays and scalars. Thus the product of
the weights is at least
$(r^2 M_{l_0,q}^\sigma)^{M^4}$. Apply the argument of §3 at
the cutoff limit to the resulting filled bound
\[
             (C r^{-2} M_{l_0,q}^{-\sigma})^{M^4}.
\]
This gives $p_q M_{0,q}^{-\sigma}$ for each singleton
and the scalar-subtracted pair. Multiplication of the two
singleton values obeys the same bound with a larger $C$ in
$p_q$. Taking the connected combination gives (1) because
the translated scalar changes no connected coefficient on
disjoint supports. The proof on the original fixed history
uses just the two estimates of Fixed period §4, the linear
and higher bounds of Physical step §6 on these marks and
the same cross-cell cover. No high-weight reference
change in that history was used.

In Fixed period (4) the remaining three errors are uniform
in $d$. More explicitly the number of roots at fine steps
is bounded by the lift count at the scaled support, and
below $q$ we used the total sum. In the window
$[q-K,q+2K]$ the periodic mesh spacing in units of the
separation is $O(a_q/d)$ and the omitted constant curl
mode has cost $O((a_q/d)^4)$ by the bounded symbol.
The spin sum uses the antiperiodic mesh with no zero
mode. The finite mesh estimate of
[Window §§4–5](../overlap_adjoint_20261205/overlap_current_comparison_window_dec26.md)
uses only the smallest allowed period for these errors.
The changes to free coefficients there are local bounds
per step on the same marked transfer. Thus after (1)
we can use **one** pair of sufficiently large matched
resolutions in both prescriptions for all the periods.
The reflected forms on the two coordinate lists differ
from $3\,1_6/\pi^4$ and $12\,1_{24}/\pi^4$ in operator
norm by less than half their respective smallest
eigenvalues, with the same small fixed smearing as in
Fixed period §4. These are connected forms. In a
comparison at the reference level the product of means
is subtracted on both sides, which commutes with the
singleton change of basis. Conversion from the chosen
resolutions to the two references now has finitely many
factors, uniformly invertible by Fixed period §2 and
the original low-column estimate in §4 there.
Taking Hermitian parts in the congruence gives
\[
            \|U_d\|+\|U_d^{-1}\|\le C                              \tag{9}
\]
on both lists, independently of $d$. This argument
bounds the cutoff **limits** of the matrices and does
not assert one uniform cutoff onset over all periods.


## 5. The joint limit

Take a countable dense set of compactly supported profiles
on an exhaustion, for each finite weight list and each
choice of coordinates. Along a sequence of retained
periods tending to infinity select convergence of all
those scalar values, the bounded matrices in (9) and
the original unit current directions. The same selection
can include all fixed probe scales used in §4. Invertibility
persists by (9). Multilinearity and (6) extend the limits
to all profiles at the orders of Fixed period §1. This
also works for bounded varying current vectors after
selection, by telescoping the finite coordinate list.
Translated scalar terms were bounded on every subset so
the joint prescriptions and the derivative rules pass
to the limit. Reflection positivity follows by closedness
on every finite matrix. For a compact half-space test
the far plane eventually misses the entire test.

On products of unit boxes supported near $z\in\mathbb Z^{4p}$
use a smooth product partition and Fourier series on
slightly larger boxes. A Fourier monomial costs
$C(1+|k|)^{mp}$ by (6), where $m$ is the single-profile
order in Fixed period §1. Integrating by parts to order
$R=p(m+4)+2$ gives absolute summability. With
$|\gamma|\le R$ the seminorm
\[
    \max_{|\gamma|\le R}\sup_y
        (1+|y|)^{4p+2}|\partial^\gamma\Phi(y)|
\]
also pays the sum over $z$. This defines a tempered
distribution extending the compact limit uniquely.
In particular insertions of the integrated odd densities
in Fixed period §5 have the same limits with the one
extra derivative on each fixed shell profile. The order
of the fluxes is preserved. These statements on the
whole hierarchy do not address conservation on shrinking
shells, the numerical energy of the vacuum or closure
of the charge algebra.
