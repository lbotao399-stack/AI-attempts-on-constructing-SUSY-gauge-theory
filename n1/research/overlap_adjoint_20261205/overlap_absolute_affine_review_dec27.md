# Independent review of the affine readings of the opposite pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Affine (1)–(9)](overlap_absolute_affine_dec27.md)
under the stated hypotheses**, working-tree blob
**19657718ceda0f542cd72a61de23152f1ac0c417**.
I verified all 21 pins against main
**b08e9fc95c559b3cebf4e21390c6cc5df74c95af** and November PDF
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed Contact and Coefficients previously and requested
the explicit placement of the divergence in Affine §§1, 3.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator.

## The rooted operation

With the five coordinates of [Parts §2](overlap_schedule_regulator_parts_dec27.md)
retain $x_1 O_1+x_2 O_2$ at the row root and $v$ on
$a\partial^c f$ at the current root. The profile correction
from the original column costs
$$
 \|a(\partial_\mu-\partial_\mu^c)f\|_\infty
       \le \frac{a^3}6\|\partial_\mu^3 f\|_\infty .
$$
This gives the first singleton estimate by
[Breaking (10)](overlap_schedule_breaking_dec26.md).
Writing the whole divergence on the shifted profile
would require summation by parts across children.
The revised placement avoids this. The entries of $v$, the two $x$ coordinates
and $e_N^i$ separately have the bound of
[Coefficients (2)](overlap_equation_coefficients_dec27.md)
since the vector of the gauge equation is bounded.

By [Charge §§1–4](overlap_schedule_charge_equivariance_dec27.md)
the pair has charge two. The constant weight-three reading
is zero since inversion is odd on the two external spinors
together and even on two equal-chirality constant slots.
The full lower kernel is retained before using equivariance
at weight four. Two curvatures and numbers are neutral.
This leaves a single affine test on either spin slot
or on either profile, keeping the positions distinct
before antisymmetrization.

The second singleton costs $L^{4-7/2}$ per step apart
from adjacent units and the errors in
[Columns (5)](overlap_schedule_columns_dec26.md).
In [Products (4)](overlap_schedule_products_dec26.md)
the forcing exponent is $-3/2+1/2+2\eta=-1+2\eta$.
After extracting $M_{s,N}^{-1/2}$ the linear recurrence
has late ratio at most $L^{-1/2+\eta}$. The missing
forcing ratio fits in $P^A$. The tail after lifting is
therefore bounded by the geometric sum with exponent
$-1/2+\eta<-1/4$. For the other steps
$\mathcal L_{N,s} L_{s+1}^4\mathcal M_s=\mathcal L_{N,s+1}$
in the stated order. The connected reading of the
unsubtracted pair gives exactly the first term of (5)
after lifting with the minus sign.

## The covariance and the first moments

In [Window §2](overlap_current_comparison_window_dec26.md)
keep the full crossing rows before restricting the inverse.
The minimizing predictor obeys the rooted gradient identity of
[Short distance (14c)](overlap_short_distance_dec25.md).
A change of tree at fixed output adds a fine gradient
with zero root values. For a gradient added to the output
choose the fine potential constant on each cell with
the prescribed change at its root. Its gradient vanishes
on the cell tree and shifts the predictor by the requested
coarse gradient. Uniqueness on the slice gives the same
shift of the minimizing lift. Thus a gradient change
at an intermediate step still drops out of both fine
linearized stencils. One can take periodic trees throughout.
The resulting $H$ has simultaneous cell translations and
summable first moments by the slice gap and the finite
composition of the stationary rows.

The spin letters have equal creation or equal removal
type. Neither the raw nor the projected contraction of
[Phase (1)–(2)](overlap_current_phase_dec25.md) joins
them. Subtracting the two conditional means in the logarithm
leaves one mixed gauge covariance with two open spin ends.
By [Spin §3](overlap_schedule_bands_dec26.md) and
[Ends (5)–(8)](overlap_occupied_ends_dec24.md) every
nonprincipal alias and its first derivative vanish at zero.
The derivative of the principal phase gives a fine affine
test, and derivatives of the band and open matrix give
constant tests. This uses the projected column, without
an inverse of the physical zero mode.

For either anchor the constant other vertex has zero
sum at each fixed link. For the changed second vertex
in (8), write $x(e')$ for the initial site of $e'$.
The sum over $z$ uses
$$
    (z_\mu-x_\mu(e')) B(z,e')+B_0(z,e').
$$
It depends only on the link type by translation.
Consequently $u$ in (9) is cell periodic. For a link
based in the cell, translate each of its copies back
by the same vector as its first root. The translated
root cells partition the whole cover. Equation (7)
now applies exactly. This works for each covariance
step, for either anchor by transposition, and for their
equal shares. The order uses the lift with its seam
signs and the spare exponential moments of Phase (4).

## Errors and checks

The two linear curls require the actual Gaussian
covariance even at the first step. Its weak prefactor
is bounded on the plateau. The normalized Taylor errors
cost $P^A t_{s+1}$ and the bare explicit-coupling terms
cost $P^A g_0^2/t_N$. The masks and short-chart tails
use the complementary terms of Window §2. One joining
step and one first error give (6) with the rooted
norms, since a shell count and one displacement cost a
fixed polynomial paid by the spare rate. Converting the
profile derivative back to mesh units costs $b_N^2$.
Finally
$$
 \frac{t_N^2}{g_0^2}|v_N|
 \le C S_N^2\left(P^A2^{-K/4}
                     +P^{A(K+1)}y^{-1/2}\right)\longrightarrow0
$$
by (3), increasing $A$ for the lifts and units.

I checked 162 constant and affine sums by integer
plaquette stencils in two dimensions, both anchors,
three origins and cell sides three, five and nine.
The kernels were cell periodic with nonzero individual
site contributions. In a separate rational Gaussian
example from a six by six grid to a two by two grid,
two different cell trees gave different potential
means and covariances and identical curl images.
I also checked ten ordered splits of (5) with
noncommuting matrices. These finite checks concern
the identities. The estimates use the cited hypotheses.

The conclusion concerns the local coefficient in (2)
with the specified two-slot units and charge pair.
It does not fix the absolute physical normalization.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
