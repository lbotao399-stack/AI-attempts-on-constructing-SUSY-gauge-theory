# Local derivatives under the original measure

## Holding a fixed set of links

Use the cutoff and fixed level $s_0$ of [the inspection bound](inspection.md).
On the interacting cover let $W_I$ be the gauge weight
times a centered coefficient on a fixed microscopic list
$I$, divided by the product of the simply connected
reference integrals. For a fixed number of bonds $B$,
in arbitrary locations, and any fixed ordered derivatives
on these bonds,
$$
 \int dU_{B^c}\sup_{U_B}|\partial^\alpha W_I(U)|
              \le C_{D_0,I,B,\alpha}(1+y)^C.                     \tag{1}
$$
This first statement is for the microscopic marginal.
The integrated bound without the supremum on undifferentiated
coefficients holds also with the full exterior vector and
positive conditional histories through $s_0$ as in
[the complete-line identity](variation.md).

Normalize the convolution $w$ by $w(1)$. The positive
function $v$ obtained by convolving the square roots of
the bumps, with the same constant normalization, dominates
each fixed derivative in modulus up to a constant. This
follows under the original integral by absorbing the
inverse powers into half the exponent. For products of
force factors against one $w$, one can instead use
$C\sqrt w$ by (1) of [the common density calculation](repetitions.md).
Use a smooth class cutoff zero near identity and one
outside a slightly larger neighborhood on which
$w/w(1)\ge1/2$. For a fixed prescribed set of
differentiated faces the resulting positive majorant
is a fixed multiple per face of the original normalized
factor plus the cut-off larger factor. The supports
stay inside the same closed cap. For value estimates
on a fractional power one can use its bounded value
on the failed domain. A smooth majorant there with
the same support is also available: for $0<\delta<1$
choose $\epsilon<\delta$ in the bump exponents.
If the maximum product of bumps is $b>0$, all first
derivatives of its logarithm on the region above $b/2$
are bounded by $C(1+|\log b|)^2$. A ball of radius
$c(1+|\log b|)^{-2}$ about a maximum stays above
$b/2$ by the first-exit estimate. The convolution
with exponent $\epsilon$ is therefore at least
$c b^\epsilon(1+|\log b|)^{-2d}\ge c' w^\delta$
in dimension $d$, after changing constants.

Insert each cut-off larger factor in place of the
original one by a square-zero mark at that face,
keeping the Wilson factor and every other face.
Its support forces a failure on the original predicates
for large $N$. Give it radius $\exp(3S_y^{3/2})$.
In [the startup estimate](step.md) at most 24 marked
faces meet a flag, so their enlarged weights still fit
a fixed fraction of the $S_y^2$ price. The total over
covers at a prescribed face with these radii is at most
$e^{-c'_j S_y^2}$. For the next steps use the singlet
estimate without a child count of [the inspection argument](inspection.md),
retaining the emitted scalar on every level. The same
proof works for several marks in one packing entry.
In the two positive readings all selected changes are
present in both factors. Hence the absolute slot bound
with any of these replacements costs at most a polynomial,
with a gain $e^{-S_y^{3/2}}$ for a prescribed change.
This proof requires no division by the altered weight.
It is the normalized control of the failed branch in
[the frame estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/hard.md) with the
color and incidence counts of the actual simple factor.

A derivative of the Wilson term costs a polynomial in
$1+y$. A ket derivative gives at most two more letters
by [the polynomial formula](deletions.md). All new
indices sum by the two anchored chain tails at the
marked bond, including on a trace. These bounds prove
the integrated estimate for every fixed derivative.
There is a smooth extension by zero at the outer boundary:
the kernel is smooth in a neighborhood of the closed cap,
the coefficients are minors and every outer weight is flat.
On a compactly cut off chart integrate once in each real
coordinate and bound the supremum by the one-norm of
the resulting mixed derivative. A finite chart partition
and the spanning left directions cost at most $d|B|$
more derivatives for one simple type. This gives (1).
A fixed list of actual differentiated plaquette factors
can be included by the same proof.

In particular in an absolute estimate one may cut chains
at $y^2$ grouped blocks and discard a specified face with
$w<e^{-y^2}$ for error $C e^{-c y^2}$ even after a fixed
power of $M$. For the latter use the power $3/4$ in
the repeated-force proof, retaining $1/2$ here.
On the remaining region logarithmic derivatives have
polynomial bounds. Split the bump product at $e^{-2y^2}$.
Above it each inverse distance costs at most $2y^2$.
Below it the $3/4$ power pays for division by $w$.
Higher log derivatives are finite sums of products
of these ratios. This truncation concerns absolute
error estimates only.

## Rectangular and square frames

Consider a first derivative on [the local columns](moments.md).
For the six clovers use one leaf in each plane with
its opposite first-direction bond. Its signed transverse
offset and its direction single out that plane and
quadrant at the given root. For the spatial columns
use their prescribed private bonds, including the
translated ones. Treat the two sets of columns separately.
Conditional on the other links these products are independent
Haar variables for the volume bound. On the cap the
differential of $U\mapsto\Pi(U-U^*)/2$ differs from
the identity by at most $\|U-1\|_{\rm op}$ in the
Hilbert–Schmidt norm on skew directions. In the logarithm
ball injectivity follows from
$\|d(\Pi\sinh A-A)\|\le\cosh(\|A\|_{\rm op})-1<1/2$.
Include the fixed leaf factor $1/4$ and offsets.
Thus in unscaled coordinates the matrix entries have
bounded volume density on a bounded set. On several
interacting blocks the ratios of their couplings and
inverses stay bounded. The common scale is immaterial
for the frame. Use the positive majorant (1) before
integrating these coordinates. No factorization of the
physical gauge density has been assumed.

For a real $d$ by $b$ array use its transpose when
$d<b$. With $d\ge b$ the volume where the least singular
value is below $u\le1$ costs $C u^{d-b+1}$. A unit
right vector with small image has some coordinate
of modulus at least $b^{-1/2}$. The corresponding column
is within $\sqrt b\,u$ of the span of the others,
of codimension at least $d-b+1$. Integrate it first.
For $Y=QR$ in thin triangular factorization the lower
part of $Q^T\dot Y R^{-1}$ gives the skew $Q^T\dot Q$,
while the normal part of $\dot Q$ is
$(1-QQ^T)\dot Y R^{-1}$. Use the exterior product
for the oriented normal. In the polar decomposition
$Y=QH$ the skew part instead solves
$$
 H(Q^T\dot Q)+(Q^T\dot Q)H=Q^T\dot Y-\dot Y^T Q .
$$
The perpendicular part uses $H^{-1}$. In either
rectangular calculation this costs $C/\sigma_{\min}$.
It is integrable for $d>b$. Cutting off the tube with
slope $C/u$ costs $C u^{d-b}\to0$ in the derivative.
This covers every single simple copy, including the
transpose for three colors, and the $d-1$ spatial
columns. There is no simple algebra of dimension six.

For a joint **square** polar (in particular two three-color
copies) keep the derivative on the rank-five surface.
Write the singular values in decreasing order. There is
no perpendicular part, and the skew equation after
diagonalization costs $C/\sigma_5$, since each off-diagonal
denominator contains two distinct singular values.
The volume with $\sigma_5<u$ costs at most $C u^4$.
Indeed take two orthonormal right directions with
images of norm at most $u$. Some two-row minor of
their frame has modulus at least $1/\sqrt{15}$ by
Cauchy–Binet. Both corresponding columns are within
$Cu$ of the span of the other four. Integrate them
first. This proves integrability on the regular sides.

At rank five the determinant is a local transverse
coordinate. Split off the simple zero eigenline of
$Y^T Y$ by its spectral circle. On the complementary
subspace the polar extends smoothly. On the line
the two extensions differ by twice the isometry
between the two null lines with sign chosen by positive
determinant. In particular the value assigned at exact
rank loss has no effect on the weak derivative. In a
matrix direction $V$ the added measure is
$$
   (Q_+-Q_-)\,\langle V,\nabla\det Y/|\nabla\det Y|\rangle\,
                        d\mathcal H^{35}\big|_{\operatorname{rank}Y=5}.
                                                                    \tag{2}
$$
Here $Q_\pm$ are the two traces, the pairing uses the
matrix metric and $\mathcal H^{35}$ is surface area.
The area on bounded sets is finite: partition by the
largest absolute cofactor. Solve for its entry, linear
in the determinant with the others fixed. All 35 graph
slopes are bounded by one and there is at most one
solution on each fiber. A cutoff near rank at most four
by $\sigma_5$ has derivative cost $O(u^3)$, and the
omitted area tends to zero by finite area on the rank-five
stratum. This proves (2) by integration by parts on the
two sides. Pull it back in the stated link charts
including the density and direction Jacobians. For a
product of repeated square factors use the jump of the
**whole product**, equivalently telescope its two traces
in the prescribed order. Multiplying jumps by the
arbitrary point value of another deficient frame would
give a different answer.

In a variation of a hard joint observation take its
weak derivative as one argument, moving it onto the
other factors against smooth tests. The resulting
finite measure acts on Borel arguments by integration.
For separated varied roots at most one such first
derivative is required per window and the volume
bounds multiply on the separate coordinates. Only
differentiate individual occurrences when their
directional tests are specified. At a common root a
higher weak derivative of a joint observation is
applied by transposition on the smooth density before
the other evaluation. No product of two derivatives
of a discontinuous observation is used.
