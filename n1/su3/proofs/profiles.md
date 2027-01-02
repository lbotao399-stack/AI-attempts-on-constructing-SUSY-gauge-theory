# Variable profiles and the integrated product estimate

OpenAI Codex, 2027-01-01. C17. Use the actual steps of
[columns](columns.md) and [trajectory](trajectory.md).
We adapt [the test estimates](../../research/overlap_adjoint_20261205/overlap_division_tests_dec24.md)
and [the connected sum](../../research/overlap_adjoint_20261205/overlap_division_connected_dec24.md)
on four signed axes. The choice of test exponent here gives
a stronger full-diagonal remainder.

## 1. Source order and norms

Take distinct square-zero labels with nonnegative radii. A current
label is odd with a direction among the 24 clover slots of
columns §1. A bilinear label is even with a direction among its
six alternating pairs. Expand linear combinations in that basis.
At the cutoff insert the exponential of the ordered labeled
columns on the left of the original ket. Place each label on the
left of its operator. In a product of $b$ odd singletons this
gives $(-1)^{b(b-1)/2}$ on returning the labels to the left,
before the sign of the label permutation. This is the field-order
coefficient. Apply the sign once to convert back to $\Phi$.
Even pair insertions use their specified ordered slots, including
when the two labels of a counterterm are odd. To undo centering
multiply by the exponential of the omitted contacts at the same
links before coefficient extraction, as in occupied §1. On mixed
ordinary and equation rows keep the mixed contact in the original
order. Distinct profiles share every common gauge variable.

At resolution $s$ use profile supremum one and Lipschitz constant
$\rho_s^{-1}$ in the physical maximum distance,
$\rho_s=L^{-\nu s}$, $\nu=19/20$. Use signed translates
$(-1)^{\sum w_\mu}$ for odd tests and unsigned ones for even.
Test on all microscopic descendants of the indicated support,
including their translates. Allow arbitrary values satisfying
the pairwise inequalities there. Each parent cell has physical
diameter at most $C a_s$ by the centered sums of child offsets.
Store the original argument cells and include all their parents
on every enlargement. On each branch, ordered monomial and
label set take the multilinear test supremum **after** collecting
the positions with common assigned data. Include the regular
six-direction and slot bounds or exceptional value bounds of
startup §1. Denote the resulting costs by $c_i$.
Use for regular and packing increments together
\[
 \|G\|_{s,r}=\sup_o\sum_{i\ {\rm rooted\ at}\ o}
   e^{2n_i} c_i\prod_{j\in I_i}r_j,\qquad n_i=n_{b_{y_s}}(X_i).      \tag{1}
\]
Here $I_i$ is the nonempty label set. Use the same expression
on extracted scalars until their spatial sum. The root of a
linear image is the parent, and for connected terms choose
one incoming marked root by label order and take its parent.
Keep this assignment with all negative mask tests. Restricting
a tuple to a smaller support is contractive, and products on
disjoint labels have the product bound.

On a short input of cover $n$ at $s+1$, subtract from a profile
its value at the root in the common lift. A test at $s$ then
has difference norm at $s+1$ bounded by $C(1+n)L^{-\nu}$.
Indeed $b_{y_s} a_s\le C \rho_s$ since
$b_{y_s}\le C b_x(1+s)^2$, $b_x/n_0$ is bounded and
$(1+s)^2 L^{-s/20}$ bounded uniformly. Use this with the
diameter $C(1+n)b_{y_{s+1}}a_{s+1}$ and the ratio of the two
Lipschitz scales. Distinct signed copies on this short patch
are separated by at least half the period. A lifted constant
costs at most four. No global constant spinor is imposed.

## 2. Prescribed diagonal preimage

Write $P_w^{\rm c}$ for columns §1 evaluated on constant one
profiles on the short lifts, zero on long and exceptional terms.
For one prescribed child, the ordinary linear bound of columns
(1) holds from the finer tests to the coarser tests with cost
$C_A L^{-w}$ for any fixed output exponent $A\ge4$. All
absolute estimates use common majorants, and gauge derivatives
do not act on profiles. For one or two arguments with zero
$P_w^{\rm c}$ the cost improves to $C_A L^{-w-\nu}$. Indeed
telescope the two profiles one at a time. Each difference has
the §1 gain with $1+n$ absorbed by a spare input cover exponent.
On all short terms at this root the constant part has the same
multiplying values and zero aggregate reading. Use columns (1)
after the same ball alignment. Flag restorations are estimated
before cancellation, with their compulsory payment. Long and
flagged inputs already have the extra power.

For one argument, or two of like parity with an even output,
define columns on profiles by
\[
 D_N^o=U_N^o\prod_j f_j(a_N o),\qquad
 D_s^o=L^{-4}\sum_{u\mapsto o}T_s D_{s+1}^u M_s^{-1}.              \tag{2}
\]
$T_s$ acts on nonscalar increments, with every scalar still
recorded. The arguments stay within the descendants of $o$
even when other links are inspected. Constant arguments give
exactly $U_s^o$ by columns (2), hence $P_w^{\rm c}D_s^o=1$.
The column norms at exponent $A$ are uniformly bounded even
if only the cell tests are imposed. To see this expand around
the value at $a_s o$, itself a descendant. On a child cell
the new difference has norm $\le C L^{-\nu}$ since its supremum
is at most $C a_s/\rho_s\le C/n_0$ with $n_0\ge L$, and its
Lipschitz part uses $\rho_{s+1}/\rho_s$. Lifting the entire
cell fixes the signs. By the first linear bound and
$\|M_s^{-1}\|\le L^{w+1/100}$ the difference terms cost at
most $C_A L^{-\nu+1/100}$ times the maximum child norm. Make
this multiplier below $1/2$. The constant part has the uniform
column bound. Restricting a support test to the cell proves
the claim in (1).

Thus a prescribed diagonal term $D_s^o v$ has exact bare
preimage $D_N^u L^{-4(N-s)} C_{N,s}v$ at each descendant $u$,
using the ordered product of columns §3. Both profiles of a
pair are taken at the **same** original site. This is necessary
even for an identity on constant tests, since later compositions
use the full two-profile operation. The two odd AP transitions
cancel on this lift. Intermediate scalar contributions remain
in the calculation.

## 3. Arbitrarily many labels

Let $(\mathcal T_s,\mathcal U_s)$ be the sum of the linear maps
$(T_s,v_s)$ over the children, without an average. Write
$(\mathcal N_s,\mathcal V_s)$ for everything else with at least
one external label, in increments and new scalars respectively.
On both levels use the same radii here. Then
\[
\begin{aligned}
 \|\mathcal T_s G\|_{s,r}+\|\mathcal U_s G\|_{s,r}
   &\le C L^{4-w}\|G\|_{s+1,r},\\
 \|\mathcal N_s(G)\|_{s,r}+\|\mathcal V_s(G)\|_{s,r}
   &\le p_s\|G\|_{s+1,r}^2,\qquad p_s\|G\|_{s+1,r}\le1/2 ,
\end{aligned}                                                       \tag{3}
\]
where $p_s\le C_{L,h}(1+b_{y_{s+1}}+S_{y_{s+1}})^C$ and the
linear constant precedes $L,h$. The linear gain $L^{-\nu}$
of §2 applies separately on each eligible label set with zero
constant reading. For the symmetric multilinear coefficient
on $k\ge2$ marked inputs of sizes $d_j$ a majorant is
$p_s^{k-1}\prod_{j=1}^k d_j$. One can require one of the inputs
to be distinguished by summing its $k$ possible positions.

To prove this, first use §2 and the $L^4$ child count for the
linear bound. For the nonlinear terms use the two tree expansions
of charged §2 with the following changes. When forming a joint
product impose disjointness of label sets and retain the exterior
sign. Positions may coincide. At the input, assign sends to
actual signed coordinates on the three lists as in columns §2.
The nonzero input monomial has no repeated coordinate within
a list. Erase matching constraints only after encoding the
target list and coordinate, with the matching checked once
on the joint configuration. The 32-slot bound at a raw root
pays the clover costs on failed supports before the independent
overcount of vertices. With these operations done, allow
independent label choices at each vertex in the positive sum.
Weights of disjoint products multiply exactly. There is no
factorial in the external label count. The ordinary exponential
and connected factorials are unchanged. Gauge derivatives of
products cost a polynomial of degree at most six in their
factor counts, absorbed with a spare weight per vertex.
Tests on a union restrict to admissible tests on each input.
The change of root and hit bounds of columns §2 leave only
a polynomial in $1+b+S_y$ using one support exponent from (1).

Rescale the individual marked costs by
$c/[(1+b+S_y)^J\|G\|_{s+1,r}]$ for a nonzero array, choosing
$J$ then $c>0$ to put the tree ratio after all these conversions
below $1/2$ at each sum. In particular the hit times $4(2b+1)^4$
is small. Apply this also in exclusion restoration and prior to
mask changes. A root belongs to the connected support, so the
rescaled rooted sum including scalars is bounded by a polynomial.
Subtract exactly the terms linear in incoming marked occurrences.
For homogeneous degree $k$ in the occurrences, assign $1/k$ of
the rescaled allowance to each of $k$ unit types and undo the
weights for the coefficient using each once. Polarization divides
by $k!$, and $k^k/k!\le e^k$ is absorbed in $p_s^{k-1}$.
Enlarge $p_s$ to sum the geometric series in (3).
Each operation is defined first at a finite label set. Restricting
to a subset by setting other variables to zero commutes with
these rules. No condition of separated positions or independent
gauge samples has been used.
