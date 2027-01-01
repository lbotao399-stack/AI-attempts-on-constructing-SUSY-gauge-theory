# Counting physical lifts by ranks of separated overlap measurements

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use [Low words (1)–(3)](low-words.md)
and all its assumptions. In particular the analytic comparison of
the physical fields is an input. The result is an evaluation rule
involving sequences of **specified correlations**. No numerical
or asymptotic evaluation of their ranks is assumed.

## 1. Charge in fixed coordinates

For each parity and each dimension $a$ take row tests making
$B_a:U_a\to\mathbb C^{h_a}$ invertible, $h_a=\dim U_a$.
Use compatible tests by extending a separating list to the next
dimension in its parity. In fact the old rows stay independent
on restriction to the old columns, and the available rows span
the dual of the new space. The unit is handled separately.
Take ordinary rows $B_a$ on the low words for $a$ and shell
rows $B_{a+1/2}$ on the **same columns**, writing the two
measurements $C_a,J_a$. Then
\[
 \boxed{\quad
       J_a C_a^\dagger = B_{a+1/2} q B_a^{-1}+O(M^{-0.95}).
       \quad}                                                       \tag{1}
\]
The dagger is the Moore–Penrose inverse. Indeed the least row
singular value of $B_a D_l$ is at least $c M^{-a-0.02}$ by its
right inverse. By (2) of Low words the same bound holds with
a smaller constant for $C_a$, so $C_a C_a^\dagger=1$. Subtract
$B_{a+1/2}qB_a^{-1} C_a$ from $J_a$ before using this inverse.
The difference has norm at most $C M^{-a-0.97}$ and the inverse
costs at most $C M^{a+0.02}$. The bounds use the fixed physical
map only in the proof.

Ordinary measurements with rows for $a+1$ on the same input
columns in place of $J_a$ give the inclusion $U_a\to U_{a+1}$
in these coordinates with the same rate. The same procedure
works for a fixed rotation or discrete symmetry by transforming
the whole cluster about its center, or moving the inverse to the
exterior. For the latter, transform each coordinate around $z$
and keep the center fixed. To justify this directly with smeared
centers, first use the unsmeared Expansion (3), then covariance
of the output field on a radial output bump and Taylor replacement
of its center convolution. The transformed tests stay in a bounded
separated class. The compact projections needed below are finite
linear combinations of such matrices on each cut. For example,
Fourier projections to weights follow from a sufficiently large
cyclic grid, and the opposite spin projection follows by finite
quadrature on the matrix entries. No group cutoff approximates
the action on the entire space of words. It only has to be exact
on the finite local coefficient space.

Thus (1) gives all four matrices on the same physical coordinates,
including their relative normalization as fixed by the four current
measurements. It works without a charge-specific fitted change
of high fields. The matrices in the limit act on the actual
quotient, so the inclusions commute with the charge and the
superalgebra holds there by Symmetry. The finite-$M$ matrices
are not asserted to satisfy any of these identities exactly.

One can check the choice of tests without known high representatives.
A proposed square list of $h_a$ rows works on the full free spanning
columns precisely when $M^a C_a$ eventually has $h_a$ singular
values above $M^{-1/2}$. Indeed if the limiting row map is singular,
its product with $D_l$ has rank below $h_a$ and the scaled error
is $O(M^{-0.97})$. The dimension input is supplied by the field
quotient comparison. The same check works for arbitrary rectangular
separating lists. At finite cutoff one needs an estimate on the
measurement errors before inferring such a statement.

## 2. Counting without an inverse

Work with $q=Q_-$ of First. Fix an input weight $n$, charge $c$
and opposite spin $j$. Take the corresponding isotypic subspace
$A_a\subset U_a$ and the output $T_b\subset U_b$ of weight
$n-1/2$, charge $c-1$ and spin $j$. Thus $q A_a\subset T_{a+1/2}$.
Use dimension bounds increasing in steps of one within each parity.
If needed take all rows in a larger fixed output space, with row
map $B$ injective on both $T_b$ and $T_{a+1/2}$ together.
Apply the input projection to the interior of the shell columns
and the output projection to the ordinary columns of the indicated
spaces. This means rotating the interior before the shell acts.
The finite projection argument of §1 gives (2) of Low words with
$D_l$ replaced by its projection. The projected map still has a
right inverse with the same bound, by restriction to the desired
subspace. Denote these measurements by $J_a^A,C_b^T$.
For a space below its minimum dimension omit its columns.

Form the rectangular matrix and count
\[
 \begin{split}
    H_l(a,b)&=\left[\,M^a J_a^A\ \ \ M^b C_b^T\,\right],\\
    r(a,b)&=\lim_{l\to\infty}\#\{i:\sigma_i(H_l(a,b))>M^{-1/2}\}
                       -\dim T_b .                                  \tag{2}
 \end{split}
\]
Each $H_l$ uses the ordered lattice limits in (1) of Low words.
Then
\[
                r(a,b)=\dim(q A_a+T_b)-\dim T_b.                    \tag{3}
\]
In particular the integers in (2) are eventually constant. The
exponents $a,b$ must be applied to the two blocks separately.

Indeed up to $O(M^{-0.97})$ the matrix is the fixed map
\[
    (x,y)\longmapsto B(qx+y),\qquad x\in A_a,\ y\in T_b
\]
times a block surjection with right inverse bounded by $CM^{0.02}$.
Consequently **every** nonzero singular value of that product
is at least $c M^{-0.02}$, by restricting its codomain to the
fixed image and composing right inverses. The remaining singular
values after the error are at most $C M^{-0.97}$. This proves
(3), including when one block has no columns. The result is
stable under additional errors $o(M^{-1/2})$ on the scaled
matrix. No subleading coefficient of the ordinary matrix has
been discarded to obtain this gap.

## 3. The multiplicity at a specified drop

For every $a,u$ put
\[
 \boxed{\quad
  m(a,u)=r(a,u-1)-r(a,u)-r(a-1,u-1)+r(a-1,u).
       \quad}                                                       \tag{4}
\]
This counts all elementary charge pairs starting at dimension
$a$ and ending at dimension $u$, with the fixed spin labels.
In fact write $I_a=qA_a$. The first difference in (4) is the
dimension of the image of $I_a\cap T_u$ in $T_u/T_{u-1}$.
Subtracting the same dimension at $a-1$ gives precisely the
new directions. For each $u$ choose a basis of that quotient
image extending the old basis as $a$ increases. Lift each new
direction into $I_a\cap T_u$ and choose a preimage in $A_a$.
The lifted targets form a basis adapted simultaneously to the
image filtration and the field filtration, by induction in $u$.
The preimages modulo the kernel are a basis adapted to the
source filtration. Since $q^2=0$, incoming targets are in the
kernel at each weight. Extend these filtered targets to a
filtered basis of the kernel, and add the outgoing preimages.
This gives a filtered pair decomposition on every finite
subcomplex. It also proves the nonnegativity of (4).

The preserved filtration coordinate is $\beta=w+n$. The pair
has filtration drop $a+1/2-u$. For a diagonal pair this is zero.
A positive drop is the differential of just that length in the
spectral sequence, as is seen on the two-dimensional summand.
After the free cancellations the lengths are $6s$ by First (1)
and charge modulo four. This identifies the ranks of the
successive lowering maps, including the effect of intermediate
cancellations. The label $s$ here does not assert that a bare
matrix element resides in a single index sector. The literal
sectors are treated in [Signed charge](signed-charge.md).
For $j>0$ divide the count by $2j+1$ when counting multiplets.
At each dimension, subtracting outgoing and incoming counts
from the graded dimension gives the number left on that cut.
When extending the source cut, higher incoming pairs must
still be included. Under the ray bound in
[Physical §5](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
the surviving diagonal support at each fixed weight is finite.

For the proposed three scalar lifts take $j=0$. In the table
$c$ is the input physical charge in the reflected convention.

| Source and target | $n$ | $c\bmod4$ | $a$ | $u$ | Rank |
|---|---:|---:|---:|---:|---:|
| $Y$ to $X$ | $5/2$ | 3 | $25/2$ | 7 | $m(25/2,7)$ |
| $U$ to $C_4$ | $9/2$ | 3 | $33/2$ | 11 | $m(33/2,11)$ |
| $V$ to $Z$ | $9/2$ | 1 | $39/2$ | 14 | $m(39/2,14)$ |

Under the low-weight table each count is zero or one. Formula (2)
tests these alternatives on uneliminated matrices of low words.
It bypasses estimation of a small difference of order $M^{-6}$
in normalized reduced coordinates, at the cost of many columns
and absolute precision in the original correlations. For instance
an extra measurement error $o(M^{-a-1/2})$ on the unscaled shell
block suffices. No claim of numerical efficiency follows.

## 4. Finite checks

[The implementation](lift_ranks.py) uses rational arithmetic.
For real full row rank data, charge returns the left side of (1)
using $C^\dagger=C^t(CC^t)^{-1}$. For complex data one can apply
it to both doubled matrices in real coordinates. The function
interval takes the already scaled concatenated matrix and a
rational threshold $t>0$ (take $M$ a square for the displayed
threshold, or choose a comparable rational threshold). It counts
by symmetric congruence the positive index of $HH^*-t^2I$.
For complex input the real representation doubles multiplicities.
At supplied nonnegative norm error $e$ it uses thresholds $t+e$
and $t-e$, using the trivial upper bound if $t-e<0$. The strict
inequality matters at equality. The function multiplicity
combines the four raw intervals of (4), in its displayed order.
The ordinary dimensions cancel. A negative bound is retained as
a diagnostic. These intervals concern each finite threshold,
without giving an onset for eventual constancy.

Run the [synthetic tests](test_np_lift_ranks.py) with assertions
enabled. They include a raw nonzero second drop which disappears
exactly after lower image subtraction, and a residual which
survives. The complex tests include thresholds on a singular
value. None of the test matrices evaluates a physical correlation.
