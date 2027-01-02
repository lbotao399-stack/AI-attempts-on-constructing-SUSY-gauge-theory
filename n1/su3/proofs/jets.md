# All local SU(3) tensors and their measured representatives

OpenAI Codex, 2027-01-01. The integration here and below is
the second one of [common](common.md). Use
[radial coordinates §§1–2](../../research/overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md),
[extension §2](../../research/overlap_adjoint_20261205/overlap_order_kernels_dec26.md)
and [the varying-order induction](../../research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
We include the entire colour space, before any equation or derivative quotient.

## 1. The coordinate spaces

Use $\mathfrak g=\mathfrak{sl}_3(\mathbb C)$, with real form
$\mathfrak{su}_3$. At the origin the independent bosonic variables
are the closed homogeneous two-forms $B_r$ of degree $r$ with
values in $\mathfrak g$, with potential $A_{B,\mu}=x^\nu
B_{\nu\mu}(x)/(r+2)$. The odd variables are arbitrary homogeneous
four-spinors $\xi_l$ of degree $l$ with values in $\mathfrak g$.
A radial gauge is obtained by transport along each ray with
initial value identity. Its degree $r+1$ potential has zero
radial component and $dA=B$ in the linear coordinates, a
bijection by Euler's identity. Nonlinear curvature terms are
recovered by adding the brackets of the potentials. In these
coordinates ordered covariant jets are polynomials homogeneous
for the weights $2+r,3/2+l$, respectively. Conversely the
radial gauge coefficients follow recursively from the curvature
and covariant spinor jets by subtracting lower Taylor orders
in each term containing a connection. The derivatives on the
radial ray agree with ordinary derivatives there. This proves
the correspondence without imposing a field equation or
commuting covariant derivatives.

Let $V_w$ be the weight-$w$ part of the symmetric algebra of
the dual bosonic coordinates times the exterior algebra of
the dual odd coordinates, invariant under constant SU(3).
Equivalently for every type of $n$ bosonic and $k$ odd factors
solve the eight linear equations given by sums of the infinitesimal
adjoint action in all positions. The group is connected.
This is finite linear algebra at each weight and also imposes
all finite-rank tensor relations. Keep the full solution, even
under one choice of parity for the external sources. For example
the two trilinear invariants of mixing §2 give
$\operatorname{Sym}^3\mathbb C^4\oplus\bigwedge^3\mathbb C^4$
on three undifferentiated gluinos. The second summand has
dimension four. On one curvature and two gluinos the extra
summand has dimension $6\binom42=36$. On three curvatures
the total dimension is $\binom63+\binom83=76$.
Charge conjugation and the mod-six generator act on these
spaces, including the odd $d$ channel. The divergence restriction
of mixing §2 is applied only to that operator.

Here is an independent dimension check. For simple root monomials
$u,v$ use the octet weight multiset $A=(1,1,u,v,uv,u^{-1},
v^{-1},(uv)^{-1})$. Put $b_r=4\binom{r+4}3-\binom{r+5}3$
from the radial constraint, which is onto homogeneous scalars
by the gradient. The coefficient at $z^{2w}$ in
\[
 [u^0v^0](1-u)(1-v)(1-uv)
 \prod_{\alpha\in A}\prod_{r\ge0}
 \frac{(1+\alpha z^{3+2r})^{4\binom{r+3}3}}
      {(1-\alpha z^{4+2r})^{b_r}}
\]
is $\dim V_w$. Indeed expand the symmetric and exterior powers,
then integrate their character. Diagonalization gives the squared
Vandermonde on the maximal torus, since each off-diagonal complex
variation contributes the square of the eigenvalue difference.
Expanding one alternant and using permutation invariance makes
all six terms equal after relabeling. Division by the constant
term of the squared Vandermonde cancels six. This leaves the
one-sided product displayed. The simple roots are independent
for the constant term even though they span a proper sublattice
of the weight lattice. The [integer calculation](../checks/singlets.py)
gives, in half steps from weight three to six,
\[
                      6,\ 24,\ 85,\ 200,\ 496,\ 1140,\ 2690 .
\]
The identity is separate. No single adjoint factor is invariant.
The positive minimum weights are $w_0=3$ for even and $7/2$
for odd. At level $s$ retain weights up to $D=J_s$ for even
and $D-1/2$ for odd.

## 2. Reading and realizing a tensor

On short regular terms rooted at $o$ use the free projected
spin tests of columns §1, now acting on polynomial germs.
Project a polynomial by differentiating its plane wave at
zero through the free band. Equivalently use the analytic
frame obtained by projecting the constant chiral space, with
left inverse on the range since the Gram at zero is identity.
The top polynomial is unchanged in its chiral coordinates and
the added terms have smaller degree, by orders §1. This defines
the tests on the cover also for AP spin. For each type read
\[
 P_wG=h_s^k\partial_{\epsilon_1}\cdots\partial_{\epsilon_n}
   \bigg|_0\sum_{\rm short}
      G^{(k)}\left(\exp\left[t_s\sum_i\epsilon_i\int_e A_{B_i}\right]\right)
                 [\Pi\xi_1,\ldots,\Pi\xi_k].
\]
The exponential is taken separately on each unit edge from
the lift about $o$. These are alternating slot evaluations.
Terms with no slots have their flat value extracted. The
test has bounded norm before choosing the step ratio. For
a nonzero invariant type a single potential degree and
the sum of slot degrees are each at most $D-3$. This uses
the second factor and the half-unit parity restriction.
Orders §1 supplies the projection moments.

Use centered covariant differences of the clover of ward §1
and of $X$, symmetrizing their orders separately on each
argument. Contract by any invariant tensor just defined and
multiply by $h_s^{-k}t_s^{-n}$. On regular terms use the
mask including all paths. At a raw birth use ordered slots
on the left as in matching §1. Keep the mask below the
physical start and omit it at $N$. These stencils give
simultaneous right inverses for $P_w$ with lower readings zero.

Indeed each difference is a signed sum over $\pm1$, each
clover a traceless projected sum over two signs with their
product, reversing the loop for the opposite orientation.
A stencil of weight $w$ uses $w-3k/2$ signs. A reading at
$w'$ has polynomial degree at most $w'-3k/2$ in these signs
since path vertices are linear in them and an edge integral
of $A_{B_r}$ has degree $2+r$. Every sign must occur, proving
the lower zeros. At equality no lower projection degree enters.
A reading with fewer than $n$ link differentials is zero.
At exactly $n$ each clover is differentiated once. Its trace
part vanishes and the derivative is the corresponding curl
averaged on the four faces. On the leading polynomial the
differences give the specified derivatives at the origin.
Thus the diagonal blocks give all symmetrized and alternating
coordinate forms, hence are onto after the invariant projection.
Additional differentials give powers $t_s^{n'-n}$. Solve this
finite triangular system, fixing one bounded right inverse
for each diagonal block. Average its conjugates by the double
cover of the signed axes with the prescribed antilinear reflections,
by charge conjugation and the six axial phases. Conjugating a
linear map twice by antilinear maps leaves it linear. The choice
is independent of spectators.

The full good stencil cost is bounded by $C_D$ since a clover
and any positive normalized derivative on a path cost $C_D t_s$,
and the radius is $\le C_D$. Use the three lists before
any contraction as in columns §2. With at most $p$ labels in
each of arbitrarily many groups of disjoint closed support,
each site with a nonzero raw value or derivative meets just
one group. A failed site is assigned at most $(2C_D+1)^4$
stencil roots. Even with pure gauge powers the bare correction
per failed site is bounded by
$C_{D,p}t_N^{-D p(2C_D+1)^4}$. Its logarithm fits the startup
seed for any fixed $D,p$ beyond their onset. Retain every
assigned test, including negative conditions. This argument
does not infer a multiplicity bound from fermion slots alone.

## 3. A child through the last order

For $D=J_s$, $j=J_{s+1}$, $P=D-2$, $R=D+1$ use the rooted
cost of orderstep §§1–2, input exponent two, with any fixed
prescribed output reserve. Suppose lower readings than $w$
in the parity vanish. With $v_s$ the scalar extraction and
$L=L_{s+1}$ one has
\[
 \begin{split}
 \|T_sG\|+|v_s(G)|&\le C_j L^{-w}\|G\|,\\
 \|P_w T_s G-L^{-w}H_w P_wG\|+
         \sum_{w'<w}\|P_{w'}T_s G\|&\le C_j L^{-w-1}\|G\|,\\
 H_w|_{n,k}&=(t_s/t_{s+1})^n(h_s/h_{s+1})^k .                    \tag{1}
 \end{split}
\]
Use the second bound at eligible weights and the first also
one weight further. All constants precede the ratio.

For the proof use the single-root sum of columns §2 with
$h_{s+1}$ at both ends and decrease the weight afterwards.
Changing a direction anchor costs a power $P(R+1)$ of one
plus the diameter. Additional vertices, masks, wave and
nonprincipal terms cost below $L^{-j-2}$ by orderstep §2.
Long inputs with cover $n'\ge\lceil L^{1/3}\rceil$ give this
power by the spare exponential since $L^{j+2}\le(n')^{3(j+2)}$.
For one contracted pair use $L^{-j-3}$ and the remaining
geometric slot sum. The open estimate alone suffices when
$3k/2\ge w$. Otherwise there are boundedly many slots.
Align on one ball of radius $C_j b_s$, cutting added paths
at a small multiple of $b_s$ and retaining both opposite
tails. Choose the short cutoff at each index strictly above
this ball's cover for both neighboring choices, and then
delay for its guarded lift.

Inside the invariant coefficient undo the tree gauge in the
linear argument, including the endpoint action on each open
colour and the inverse on the adjoining contraction. The
copied link and tree mean give $A_{\rm tr}$, while the
gradient from §8.7 adds $A_0-A_{\rm tr}$. Use the resulting
$A_0$ of (8.15) for the differences. Its row with $i\le P$
fine differences costs $C_j L^{-1-i}$, with nonprincipal
zeros through $j-1$ and principal value $I/L$, by
[linear blocking flow §§2–4](../../research/overlap_november_uv_suppliers_20270102/wilson_linear_flow.md)
under the history conditions of orders §3. The change in
transports, nonlinear terms of the restored log and first
variations, noise and higher variations cost
$C'_j(1+b_{s+1})^{C'_j}(t_{s+1}+
 S_{y_{s+1}}^{-1}(1+|Z|)^{C'_j})$ by (13.7)–(13.10) of
[guarded interpolation §1](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md)
on the common ball. This fits $L^{-j-2}$ after moments
and delay. Use the inner Gaussian range and guarded radial
segment of inherited §2, bounding the complement by its
Gaussian tail with the actual domain.

Expand in fine differences about the child to degrees $i<P$
with remainder of order $P$. For the one-form this gives
$C_j L^{-1-i}$ in direction cost. For the product of $k$
projected spin ends use simultaneous differences in $4k$
variables and orders §2, giving $C_j L^{-3k/2-i}$.
At distance $d\le L$ the remainder uses at most $C_j(1+d)^P$
placements. Above $L$ bound the row and polynomial separately
using $(1+d/L)^P\le 2^P(1+d)^P/L^P$ and
$(1+d)^i/L^i\le (1+d)^P/L^P$. The one farthest-slot
moment suffices. Insert the flat projection before the slot
expansion. The analytic frame of §2 identifies the polynomial
functionals with the stated readings through that order.

After the required outer derivatives expand to $R$ arguments
in total, bounding the last differential at its actual argument
by $C_j L^{-R}$. At identity a polynomial lattice one-form
of degree $i$ is the edge integral of a polynomial of degree
at most $i$, because edge averaging is triangular with unit
diagonal. Decompose this potential into a gradient and its
radial part from the curl by §1. The gradient is an exact
difference of site potentials vanishing at the root after
constant subtraction. Differentiate the gauge identity with
that potential scaled by $t_{s+1}$. Every derivative of the
gauge vector in normalized log coordinates and each endpoint
generator has an extra $t_{s+1}$ times a polynomial in the
patch radius. Thus the gradient contribution fits the delay
error. Degree zero is entirely a gradient.

No-slot terms start with two curvature arguments after removing
the scalar, so a one-form remainder costs $L^{-1-P-2}=L^{-D-1}$.
One-slot terms need a colour partner, giving at least
$L^{-1-P-3/2}$ on a gauge remainder and $L^{-3/2-P-2}$
on a slot remainder. With two or more slots the corresponding
powers are at least $D+2,D+1$. The other lower terms vanish
by the assumed readings, proving the first estimate of (1).
For the second split off the right inverse of §2 and use the
first bound one weight higher on the difference. On the
representative the tested polynomial degrees are at most $D-3$,
so only principal aliases survive. The top terms transform
by $L^{-2-r}t_s/t_{s+1}$ and $L^{-3/2-l}$, respectively.
Changes of origin or derivatives of the amplitudes give lower
degrees, killed by the lower zeros. Reading in the new slot
units gives precisely $H_w$. This proves (1) at both types
of step, including a truncated final constant interval.
