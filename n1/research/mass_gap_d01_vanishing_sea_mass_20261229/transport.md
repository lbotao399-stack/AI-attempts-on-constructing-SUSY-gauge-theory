# A bound on the original bare current matrices

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

## 1. The required precision

In this note use the **original fixed order** on the common
microscopic lattices of
[Common (1), (4)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md).
Write $l$ for its fixed ratio, $n$ for its depth and $j$ for
its levels. On a fixed terminal plateau of [Start](start.md),
$n=kN+O(1)$ with $k$ fixed. All the arguments below concern
the massless unmarked flow. The two slots of a separated
bare two-point test will be treated as single insertions.
One bound is needed that does not follow by multiplying
the separate factor-of-two bounds in
[Inverse (2)](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md).

Let $M_j$ denote the original $24$ by $24$ matrices of
Inverse (1) for weight $7/2$. Use the reference field with
bare coefficient $C^1$ in
[Matching (1)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
For every $\epsilon>0$ one has
$$
 \begin{split}
 B_n&=a^{-7/2}(C^1)^{-1},\\
 \|B_n\|+\|B_n^{-1}\|&\le C_\epsilon
                       \exp(C_\epsilon n^\epsilon).              \tag{1}
 \end{split}
$$
Thus even if $\theta$ is very small one can choose
$\epsilon<\theta/2$. Throughout the original estimates take
$l$ sufficiently large before the letter weight $h$ and
the initial delay, as in Inverse. Only finitely many additional
pre-ratio constants below are needed, independent of $\epsilon$.
All the estimates can instead start above a fixed level
with larger $x_j$ since finitely many remaining factors and
their inverses are bounded by Inverse.

We give the details. The essential cancellation is that a
one-slot mark **before** dividing by its link unit starts
at field degree one. Its fluctuation correction at degree two
can have three slots, but its flat one-slot correction is
identically zero. Dropping the three slots before iteration
would lose the claimed precision.

## 2. Comparison on a stationary history

Use $y=x_{j+1},\ g=y^{-1/2}$ and $p=C_{l,h}(1+b+S_y)^C$
as in [Match §1](../overlap_adjoint_20261205/overlap_window_match_dec25.md).
In particular $p=y^{o(1)}$ and $t_i=\tau(x_i)$ is comparable
to $gS_y$ for $i=j,j+1$. Here and below a polynomial cost
$p$ can increase a fixed number of times. Use the common
powers of the cover weight and the gauge directions of
[Components §1](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md),
[Local §1](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
and [Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md),
including exceptional values. The all-axis spin specialization
uses [Hierarchy §§2–4](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
All short lifts carry the specified spin transitions.

First work in unscaled link variables without $h$. Start at
a fine root with $F_p X_\alpha$ of
[Insertions §§1–2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md)
and project the open slot on the Wilson wedge. Take the jets
through order two. For the backward recursion put
$$
             \mathcal A_j=l^{7/2}l^{-4}\sum_{u\text{ child}} .
$$
Evaluate at stationary fine links for coarse links, with
the input graph of
[Stationary (1)](../overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md),
zero additional wave, and the single open end of
[Rectangular (6)–(7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md).
Apply $\mathcal A_j$ to the outgoing insertion and keep the
two jets again. Denote this column by $H_j$. Its order zero
vanishes by color and its first derivative has constant
curl and constant slot reading equal to the identity.
Indeed a constant curl gives $l^{-2}$ on the fine mesh
and the constant band test gives $l^{-3/2}$ at *each*
child. These are Linear §§3–4 and
[Ends (5)–(8)](../overlap_adjoint_20261205/overlap_occupied_ends_dec24.md).
Neither the derivative of an end nor that of its projection
on a zero constant term contributes.

Here are uniform kernel bounds for this recursion. Keep the
linear part as a coefficient in ordinary plaquette curls
and projected flat slots, summing absolute coefficients at
one root with weight $e^{c r}$, where $r$ is the sum of
distances to the root in lattice units. Take a small positive
rate independent of $l$. For a column of zero reading the
total coefficient for each plane, color and spin is zero.
In fact the sum over the slot position is in the zero
momentum band, and a constant curvature tests all six planes.
Subtract from the product of the open row and the curl row
the product based at the root with the same indices. The
undifferenced exponential sums are $Cl^{-3/2},Cl^{-2}$.
One fine difference costs an additional $l^{-1}$ in either,
by Linear (2) and Stationary §3, using November Theorem 8.1.
Telescoping one displacement at a time gives on this subspace
the operator bound
$$
 C l^{-1}\sup_{r\ge0}r\exp[-c(1-C/l)r].
$$
Here the new length is bounded by $C+Cr/l$ plus the two
row displacements, and the weights on those displacements
fit in the uniform row estimates. The argument is on the
cover. Incrementing a plaquette keeps its plane. Split off
the clover with projected slot at this level. Its cost and
that of its image are bounded independently of $l$. This
proves a uniform bound before choosing $l$ on the linear
tensor by geometric summation.

Realize the linear tensor covariantly by transporting its
curvatures and its slot to the assigned root along coordinate
paths and projecting at the reference. In order two subtract
this completion. By the lower zeros the difference kills a
gauge gradient in either variable and lies in the flat band.
Use the axial expansion of Stationary (4) as in
[Tree §3](../overlap_adjoint_20261205/overlap_window_tree_dec25.md).
For its inherited part keep two curl rows and one end in
the original representation. The bound on the inherited
map is
$$
                 Cl^{7/2}(l^{-2})^2 l^{-3/2}=Cl^{-2}.
$$
All forcing has a uniform $C_l$ bound at a smaller fixed
rate. It uses the already bounded first jet, one further
derivative on an end or the stationary link second derivative,
and the path and projection changes of the first completion.
The inverse derivative is $-A^{-1}(dA)A^{-1}$ on joined
rows, so the required connected length is bounded by the
sum of theirs. Path powers are paid by the rate decrease
on the forcing only. Thus the second jet also has bounded
exponential sum, with constant allowed to depend on $l$.
These arguments use the projected tensors in the ambient
space exactly as in Tree. A first-order curl representation
need not be unique. We use the inherited representation
at each step, with its specified completion and the
resulting second-order difference.

## 3. The flat correction

In addition to $H_j$ keep a three-slot tensor $R_j$ at
flat links, initially zero. For one step write $A_1,A_2$
for the linear and quadratic terms of the outgoing single
open insertion using the input jets $H_{j+1}$, including
$\mathcal A_j$. Write $W_i$ for the unmarked occupied
exponent jets of
[Loop §2](../overlap_adjoint_20261205/overlap_window_loop_dec25.md).
Attach an odd variable to the insertion so the total
mark has even parity. In that order the additional tensor is
$$
 R_j=\mathcal A_j\mathcal T_3 R_{j+1}
       +\beta_{j+1}^{-1}
         \left[\mathbb E\{A_2(Z,0)+A_1(Z,0)W_1(Z,0)\}\right]_3 .   \tag{2}
$$
Here $\mathcal T_3$ keeps the three flat open ends, the
subscript on brackets is exterior degree and $Z$ has the
ideal fixed-output covariance of Loop. Products use the
same source convention for the whole expression. To see
this formula, before the gauge average the insertion adds
one open letter to the outgoing logarithm, by Rectangular,
also in the presence of the stationary displacement.
Take the term linear in its independent variable in Loop
(2). The constant insertion is zero. Through total degree
two in link field and fluctuation unit the stationary terms
give $H_j$. Terms linear in a centered Gaussian vanish,
including a single such factor with a deterministic field.
The cubic covariance at zero external field vanishes
by the invariant color covector argument of Loop §2.
A conditional mean over trees of a linear insertion is
independent of the internal tree, since the tree change
fixes the output roots. The order-two flat average
is precisely the bracket in (2) with its one-slot part
deleted. Each summed one-slot coefficient at flat links
is an invariant adjoint vector, hence zero at **each**
slot position. This also kills the one-slot contraction
of the incoming $R_{j+1}$ at flat links. The remaining
part of $W_1$ in (2) has two slots. The degree-two
unmarked input correction of Match (3) and the wave
cannot contribute at this order since the naked
insertion has no constant term.

The source on the right of (2) has connected exponential
sum at most $C_l/y$. In the product of linear jets join
the two kernels by the fixed-output covariance and sum
from the mark as in Loop (4). The row of that covariance
has exponential decay at fixed $l$. The inherited bound
is $Cl^{7/2}(l^{-3/2})^3=C/l$ in the weighted sum at one
root. Choose the smaller rate on the forcing first and
keep it for all three ends. Since $x_j\le x_{j+1}$,
$\|R_j\|_c\le C_l/x_j$. There is no long accumulation
of rate losses.

## 4. Reentry on the actual integration

Place $H_j$ through its second completed jet and $R_j$
through its transported flat value, then divide both by
$h t_j$. Call the sum $V_j$. Use the common rectangles,
length cut and good masks of Match §1 and correct the
short reading to one with the clover. At the bare end
use the actual raw stencil. On the common weak chart
at that end it gives the stated projected jets. We obtain
$$
       P_{7/2}V_j=I,\qquad \|V_j\|_A\le C_A .                        \tag{3}
$$
Indeed the leading tensor has a pre-ratio bound and the
norm of a transported curl divided by $t_j$ costs only
fixed position powers, including the anchored directions.
The positive derivatives of transports and the higher
orders have an additional small factor at fixed $l,h$.
The flat correction costs at most $C_{l,h}/(x_j t_j)$.
Shortening the comparison costs $p e^{-c_l b}$ in the
jets. Finite history errors have the same bound with
the side $n_j$ in place of $b$, by Tree §4. More
explicitly the finite stationary and end sums use the
same lifts until the first winding row. A missing length
costs an exponential tail in the side. The estimates
on zero reading, second order and (2) sum the resulting
errors geometrically, or one can use the cover kernels
directly in the comparison and charge each local cut
on the step where it occurs. No truncation is made in
the physical integral.

For the actual unmarked representation of Match §§2–3
let $T_j$ be its linear marked operation. Then
$$
 \left\|\mathcal A_j T_j V_{j+1}
           -(t_j/t_{j+1})V_j\right\|_A\le p/x_{j+1}.              \tag{4}
$$
We spell out the order estimates in this application.
First undo $h t_{j+1}$. The error needed now is $pg^3$.
On the protected rectangles use the expansions through
degree two, giving order two to (2), the wave and the
incoming unmarked scalar and positive corrections.
The scalar here has the reset bound $pg^2$, with no
expansion of it. A term involving it and the naked
mark has order at least three. At orders one and two
the only marked occurrence is the linear and quadratic
open insertion with the occupied and gauge terms of
§3, or the flat three-slot input alone. For the first,
the derivative of the clover on the link chart and
the open end have polynomial bounds in the attached
lengths through eight derivatives. The same holds
for the completed comparison by the exponential sums.
Every logarithm or normalized derivative of a logarithm
in that chart costs $pt$. The Taylor remainder therefore
costs $pg^3$ through six normalized derivatives, also
when three or more differentiated arguments are present.
Changing the flat three-slot transfer to the actual one
has cost $pg^3$ by its $O(1/y)$ size. Returning from
axial coordinates includes the first transport correction
of the leading term in $H_j$.

For the integrations and cumulants the proof of Match §2
applies term by term. On the short lists remove the interior
profiles at cost $g^{-C}p\exp(-c_l S_y^2/(1+b)^C)$, and
use [Generated §§2–3](../overlap_adjoint_20261205/overlap_occupied_generated_dec24.md)
for the joint mean through degree two, the cubic and
the flat covariance. A pair between distinct kernels is
summed from the marked one. In the covariance over tags
subtract the common linear conditional mean as above.
A long attached row costs $p e^{-c_l b}$. A change of
good masks retains the difference on the original
support with a compulsory failed test. Use a small
single-label radius as in Match §2 and cancel it by
linearity. All exceptional and tail terms have the
same reserves, including the raw term of Insertions §2.
On the remaining regular sums multiply factors of order
$r$ by $\zeta^r$ as there. The distinguished hit is
bounded by $p$ on $|\zeta|\le c g^{-1}(1+b+S_y)^{-M}$
with $M$ sufficiently large and fixed. Undoing three
powers gives the stated $pg^3$ for the rest. The incoming
unmarked remainder in Match (4) costs at most
$p x_{j+1}^{-11/8}$ times a marked factor $pg$ on
these lists, again sufficient. This proves (4) after
division. It requires no Taylor expansion of a flagged
coefficient.

Construct normalized columns $\widetilde U_j$ in this
representation by Inverse (1), with matrices
$\widetilde M_j$. Set $G_j=\widetilde U_j-V_j$.
By (3), $P_{7/2}G_j=0$. Linear (1) gives
$$
 \|l^{7/2}\widetilde M_j-(t_j/t_{j+1})I\|
     +\|G_j\|_A\le (C_A/l)\|G_{j+1}\|_A+p/x_{j+1}.                 \tag{5}
$$
Indeed the error before division is bounded by (4)
plus $C_A/l$ times the zero-reading input. Apply the
bounded reading, subtract $V_j$ times the new reading
and multiply by the inverse, bounded by two by Inverse
(2). The constants on the inherited part precede $l,h$.
With $G_n=0$ and $C_A/l<1/2$, (5) is
$O_\eta(x_{j+1}^{-1+\eta})$ for every $0<\eta<1$,
by monotonicity and geometric summation.

## 5. Comparing placements

The normalized matrices of two placements need not
agree separately. Use a fixed sufficiently high level
$i$, with side large compared with $b(x_i)l$.
At one assigned root insert a label averaged over its
microscopic descendants, with all the transition signs
of Inverse (1). Use the **same** descendant choice in
both representations, including any grid averaging.
On the open flat neighborhood at $i$ take the coefficient
of that label in the logarithm after division by the
line. This is intrinsic. The unmarked parameters agree
by Match §3. All flags vanish there and an odd increment
has no scalar. Thus the one-slot tensors there are equal
after multiplying the two normalized columns respectively
by $M_i\cdots M_{n-1}$ and
$\widetilde M_i\cdots\widetilde M_{n-1}$.
This is a statement about a label kept at its assigned
parent, so no zero-momentum spin mode is assumed.

Differentiate that identity at flat links with $t_i$
times the radial constant-curvature potential on the
short ball about the assigned root, extended by zero
outside a larger embedded ball. Contract the slot with
the band projection of the plane wave with all four
momenta $\pi/n_i$, value normalized at the root, and
multiply by $h$. On either normalized column the
resulting matrix differs from $I$ by at most
$$
                     C/n_i+C_A e^{-(A-1)m_l},
       \qquad m_l=\lceil l^{1/3}\rceil .                            \tag{6}
$$
Here the plane wave is taken on the actual spin
lattice. The projection differs at this momentum
from the constant band by $O(1/n_i)$ by the uniform
strip of [Bands (3)–(4)](../overlap_adjoint_20261205/overlap_occupied_bands_dec24.md).
On short lifts the remaining phase difference costs
$C d_o/n_i$ with $d_o$ the slot distance. The moment
in Components §1 pays for it. The derivative of a slot
projection on an undifferentiated one-slot coefficient
has zero contribution by color. The extended affine
direction is in the anchored derivative unit up to a
fixed constant everywhere. All long regular terms are
then paid by the cover reserve of Inverse (2). In
particular (6) uses no derivative on a failed branch.
Take the sum in (6) below $1/2$, first increasing $l$
and then the fixed level. This compares the two
products and their inverses by bounded left factors.

Finally the scalar ratios in (5) telescope. The product
and inverse of the remaining matrices after the powers
of $l$ have been removed cost at most
$\exp(C_\eta\sum_{j=i}^{n-1} x_{j+1}^{-1+\eta})$ times
a fixed constant. The finitely many levels below $i$
cost a fixed factor. Both $t_n$ and $t_n^{-1}$ have
polynomial bounds. Substitution in Matching (1) proves
(1) by taking $\eta<\min(1,\epsilon)$. We need no
anomalous dimension for the curvature–gluino field.
