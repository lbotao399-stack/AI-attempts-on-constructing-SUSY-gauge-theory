# Twenty-one local columns in the retained measure

OpenAI Codex, 2027-01-01. C14.2, C17, D01.2. Compare
[the spatial prescription](../../research/overlap_adjoint_20261205/overlap_slice_target_dec23.md)
and [local moments](../../research/overlap_adjoint_20261205/overlap_spectrum_moments_dec25.md).
We give the SU(3) mark and its numerical calibration. We work at
zero mass on [trajectory](trajectory.md) throughout. Here $\beta$
is the bare parameter, $g^2=6/\beta$, $y=y_N$, $a=a_N$, $d$
the period and $n=d/a$ as in [hybrid](hybrid.md).

## 1. Spatial frame and common numerical matrix

In addition to the twelve columns of tiles §1 take seven
different spatial plaquettes based at the site. Use the four
quadrants of plane 12, then the first three of 13, in sign order
$--,-+,+-,++$. Traverse the signed first axis then the signed
second, returning by the negatives in the same order. Write
$Z_j^a T_a=\Pi_0(U_j-U_j^*)/(2g)$ for their columns.
Take the first seven unit vectors by ordered Gram–Schmidt
with positive residual lengths, and complete to a positive
orthogonal frame by the oriented normal. At deficient rank
set the whole frame to zero. Use these eight columns and $Z_1$
as the spatial nine. Each plaquette has a private edge (its
opposite parallel edge to the first run). At fixed other links
the seven products therefore have independent Haar variation.
The rank loss is Haar null since a nonzero seven-minor is real
analytic on the connected group product and one can assign
seven small independent Lie directions. This remains null
for every finite undivided coefficient. The tests themselves
are defined everywhere, and have spatial radius two.

The adjoint has determinant one by connectedness. Thus the
normal is equivariant as required in hybrid §1. Under fundamental
conjugation the Lie action $X\mapsto\bar X$ has determinant
$(-1)^5=-1$ from the five imaginary symmetric generators,
the three real skew ones being fixed. The last frame vector
accordingly has an extra minus under this transformation.
Use the corresponding image when transforming a test. Full
time reflection leaves spatial orientations unchanged.
Finite reflected or permuted lists can also be included by
using their transformed ordered faces in the same calculation.

Define $G_{ij}$ on the 21 columns as the common mean dot
product in **eight independent copies** of the Gaussian
curl in tiles §5. Use one shared face array per copy. In
Fourier coordinates a positive forward plane has row
$(e^{ik_\mu}-1)e_\nu^T-(e^{ik_\nu}-1)e_\mu^T$ applied to
the scalar Laplacian inverse square root on the bonds,
with zero assigned at zero momentum. For negative directions
translate the plaquette back one step on each negative axis
and multiply by the product of the signs. Take the positive
four-leaf averages for $Y$, then form the same frame and
rank-six polar map. This prescription includes all cross
entries. The clover block is (10) of tiles times the plane
metric. The spatial block is
\[
 \begin{pmatrix}1_8&\mu e_1\\ \mu e_1^T&4\end{pmatrix},
 \qquad \mu=\Gamma(9/2)/\Gamma(4)=35\sqrt\pi/32 .
\]
Indeed on one face the colour variance is $1/2$ by the
symmetric momentum integral, so $|Z_1|^2$ is gamma with shape
four and unit scale. The first frame vector is its direction.
The remaining seven are orthogonal to it and $4-\mu^2>0$
by strict variance. We require no independence of the seven
faces. In particular a joint contraction with one normal and
a clover vector vanishes by colour reflection in the Gaussian
law. The full numerical matrix is positive semidefinite by
its common Gram realization.

## 2. Transfer to the calibrated density

Uniformly in the site and pair,
\[
      |\mathbb E_0(h_i\cdot h_j)-G_{ij}|\le C\beta^{-1/60}.          \tag{1}
\]
Here $\mathbb E_0$ is in the original normalized vacuum.
We give the estimates since tiles (1) had a strictly positive
lower mass. The log **second moment** of the normalized
density relative to pure is at most
$Cn^4(1+\log\beta)^C\beta^{-199/100}$ by the proof of
pressure (2) at zero. Its inputs hold by trajectory (5),
$\log n\asymp\beta$ after the period-dependent delay, and
the fitted equal ternary sides with four seams. All local
means may first be averaged over the whole torus by translation
with the AP signs restored.

Work first on the pure torus with $B=\lfloor\beta^{1/12}\rfloor$
in place of the box length of tiles §§3–5, $\delta=\beta^{-1/60}$
and $W=n^4$. Use those sections' tree and open transverse
Gaussian estimates directly on boxes of side $B$ to $2B$.
There is no compression in this pure application. Indeed
the upper bound drops crossing factors after reserving half
the action, the lower bound integrates the transformed
crossings in the $g$ ball, including the periodic cut.
The good-box link bound is $C_A g B^{5/2}$, the scaled
linearization error of any face is $C_A g B^5\le C_A'/B$,
and the transverse lower array has $g B^2(1+\log\beta)=o(1)$.
Thus (8) of tiles uses free factor one here. The log cost
including masks is $O(W(1+\log\beta)^2/B)=o(W\delta^4)$.
The bad-box tilt needs no determinant payment. Omitted
positions and the scaled face squares there, plus bad
volume and energy, cost at most $C W\delta^2$ except at
pure probability $C\exp(-cW\delta^4)$ by the energy and
Gaussian exponential moments in tiles §4. This covers all
finite lists of the stated faces by bounded multiplicity.

On a good interior the seven face rows on a single colour
have Gaussian covariance bounded above and below uniformly.
Each has its own edge in the adjoint of the curl, so the
lower bound follows from $\|B_{\rm curl}\|\le\sqrt{24}$,
exactly as in tiles §5. Conditional on six columns, the
remaining one has isotropic variance bounded below and at
least two normal directions. The large-coordinate argument
of that section gives $P(\sigma_{\min}<4\delta)\le C\delta^2$
for these seven, and $C\delta^3$ for the six clovers.

Multiply each frame by the ramp of tiles §5 at its least
singular value. Its Lipschitz constant is $C/\delta$.
Indeed in thin QR with positive diagonal, $dQ$ normal to
the seven columns is $(1-QQ^T)dZ\,R^{-1}$. The strictly
lower triangle of $Q^TdQ$ is that of $Q^TdZ\,R^{-1}$,
since $dR\,R^{-1}$ is upper triangular. Skew symmetry
controls the rest. The normal is the Hodge dual of the
wedge of seven unit columns. Integrate the derivative with
the ramp exactly as for the thin polar. The normalized
counting norm of either small-rank indicator is at most
$C\delta$ outside Gaussian probability $C e^{-cW\delta^4}$
by the upper ramp between $3\delta,4\delta$, its mean
bound and Lipschitz constant $C/(\delta\sqrt W)$.
For the full linear columns the normalized norm is bounded
with exponentially small exceptional probability.

For each individual column or sum of two, its ramped
normalized counting norm over the retained interiors has
Lipschitz constant $C/(\delta\sqrt W)$. Its squared mean
differs from its mean square by at most $C/(\delta^2 W)$.
The mean square is compared on the full good interiors
with the corresponding periodic and infinite Gaussian
values as follows. Couple open and periodic curl projections
on the same independent standard face Gaussians. Their
difference has rank $O(W/B)$ by the intersection argument
of tiles §5, with operator norm at most two. The precision
change is $O(1/B)$. Hence the normalized root mean square
change of the combined linear lists is $O(B^{-1/2})$,
also on an arbitrary retained subset. At one periodic site
the full covariance differs entrywise from infinite by
$O(1/n)$ by the Fourier derivative bound $C/|k|$ of tiles
(9), including translations. Square-root coupling costs
$O(n^{-1/2})$ even at singular covariance by monotonicity
of the positive square root. Both changes after the ramp
cost $O(1/(\delta\sqrt B))=o(\delta)$. Omitted fractions
cost $O(\delta)$ in counting norm and removing ramps costs
$O(\delta)$ by the rank estimates. The same bound includes
actual chart errors $O(1/(B\delta))$. Concentrating the
ramped norms at excess $\delta$, then polarizing, proves the
pair estimate for the spatial average up to $O(\delta)$
outside pure probability $C e^{-cW\delta^4}$. The log
upper cost of the boxes was already allowed in that rate.
Cauchy–Schwarz with the second moment above gives the same
rate with reduced constant under the true zero-mass law.
Every actual pair costs at most $C\beta$ everywhere.
Translation now proves (1).

## 3. Concentration with open occupied output

For $Y_0=a^4\sum_z b_z H_z$, $|b_z|\le1$, with arbitrary
scalar stencils of hybrid §1, let $m_0=\mathbb E_0 Y_0$.
Then on the same histories as hybrid (2)
\[
             \int |Y_0-m_0|^2\,d|\rho_t|\le C a^{5/2}.              \tag{2}
\]
Insert two commuting square-zero variables for $Y_0$ and
its complex conjugate. By hybrid §1 on entry and columns
(1) on subsequent steps a degree $p=1,2$ increment including
its new scalar costs per parent at most
$Q^{2p-1} a^{4p} L^{6pr/5}$ after $r$ steps, $Q=C(1+y)^C$.
The even linear cost with all children is $\le L^{6/5}/2$.
The product in degree two is paid by the spare power of
$Q$ by profiles §3. Summing scalar costs at $n^4 L^{-4r}$
parents gives $CQd^4$ in degree one, $C Q^3 d^4 a^4$ in
degree two. Each remaining degree $p$ increment summed at
$t$ costs $\le Q^{2p-1}d^{4p}L^{-14p(N-t)/5}$ by $V_t\le V_t^p$.
Read the empty output first. The difference of its linear
scalar from the physical mean costs
$\le C K_t' Qd^4 L^{-14(N-t)/5}$ by vacuum (1),(5).
Subtract the means in the exponential on the two variables.
At joint degree the numerical terms are the joint scalar
and product of linear differences. All others contain at
least one stopped increment. Evaluating by $\xi$ costs
$2^{8V_t}$ and gives exactly the positive integral on the
left by variation §1. Its bound
$C e^{C A_t}(1+d+y)^C(a^4+L^{-14(N-t)/5})$ proves (2).
In particular on a fixed compact box all 21 counting
squares $a^4\sum |h_i|^2$ are bounded by a fixed constant
outside $|\rho_t|$ mass $C a^{5/2}$ by (1),(2). Each mixed
product with bounded deterministic compact weights differs
from its discrete $G_{ij}$ sum in $L^2(|\rho_t|/K_t')$
by $O(y^{-1/60})$.
