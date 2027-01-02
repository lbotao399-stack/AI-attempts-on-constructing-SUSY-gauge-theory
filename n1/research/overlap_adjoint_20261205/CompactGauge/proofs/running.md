# The gauge logarithm in the original link units

## Trace and finite shifts

For a simple ideal let $l=\dim L$. Write $\ell_L$ for the index
of the given link representation, so
$-\operatorname{Re}\operatorname{tr}_L(XY)=\ell_L(X,Y)_{\rm bas}$
in the basic form with long roots of square two. This is the trace
index of the entire chosen sum, including any diagram copies.
The adjoint has index $2h^\vee$, as in [the index calculation](index.md).
In a kinetic-unit direction the adjoint Casimir entering the bubble is
$C_A=h^\vee/\ell_L$. In a unit direction for the Wilson metric
$-\operatorname{Re}\operatorname{tr}_L/l$ it is
$\mathcal C=2l h^\vee/\ell_L$. These follow by dividing the same
adjoint trace by the respective metric factors. In particular the
defining $SU(3)$ gives $3,18$, not the adjoint dimension eight.

The Wilson price $s(u)=1-\operatorname{Re}\operatorname{tr}_L(u)/l$
has second-order term $\|X\|_{\rm kin}^2/(4l)$ at $\exp X$.
The logarithm of $w(1)/w(\exp X)$ has second-order term
$\kappa\|X\|_{\rm kin}^2/2$. To see this differentiate the convolution,
integrate once by parts and use simplicity for its Hessian.
For a unit kinetic generator $T$, $\kappa=\|X_T f\|_2^2/w(1)$
with $X_T$ its left derivative. Both odd terms through three vanish
by inversion. Thus the exact price used at entry is

$$
 W_\beta=e^\beta w(1)\exp[-(\beta+2l\kappa)s]\,
                w\,e^{2l\kappa s}/w(1).
$$

Leave the last factor intact even at a zero. The finite shift in
$g_0^{-2}$ is $\kappa$, since $\beta=2l/g_0^2$. At a smooth connection
the squared-chord action divided by $g_0^2$ tends to the integral
of $\|F_{rs}\|_{\rm kin}^2/(2g_0^2)$ summed over increasing planes.
Haar in translated fluctuation coordinates has constant leading
Jacobian. Each fluctuation derivative of the smooth amplitude costs
one $g_0$ and odd Gaussian terms vanish. There is no additional
one-loop logarithm from these amplitudes.

## Small momentum calculation

First take the perturbative coefficient at a fixed cutoff, then its
ultraviolet logarithm. Take a transverse polarization 1 at momentum
$q e_4$ with $q=ap$ and $p\ne0$ fixed. For this calculation alone
pin the gauge and ghost fluctuations at a common positive physical
scale $\mu$ and put $m=a\mu/2$ on the spin line. The pole coefficient
does not depend on this comparison pin.

In the background divergence slice with unit gauge-fixing coefficient
the free vector and ghost denominators are
$\sum_{\substack{\nu\\\mathrm{axes}}}4\sin^2(k_\nu/2)$ before the pin.
Indeed the curl and divergence squares add to the scalar Laplacian.
For a connection plus fluctuation $B$ the ordered face product at
degree two, counting a difference as degree one, has log
$\partial_r B_s-\partial_s B_r+[B_r,B_s]$. The first two terms are
the linear edge differences and the third the cross commutator of
the sides. A single-edge Baker–Campbell–Hausdorff correction gets
one further difference. The ghost is the variation of the slice
at zero fluctuation. Commuting the covariant derivatives in the
quadratic form and adding the second variation of curvature gives

$$
 -\nabla^2\delta_{rs}-2\operatorname{ad}F_{rs},\qquad -\nabla^2 .
$$

The two curvature terms have the same sign, one from each operation.
The background vertices of degrees one and two in the external field
start at momentum orders one and zero. Remaining terms have an extra
power by the finite product expansion. For the fermion the only pole
is [the free overlap pole](finite.md). The marked contour derivatives
in [lift](lift.md) have every momentum moment. A constant Cartan
link shifts the momentum by its weight, giving the first vertex
$i\gamma_\mu(-i\operatorname{ad}T)/2$ in kinetic units and an error
bounded by $C(|k|+|q|)$. Two halves cancel the propagator factors
of two. The fermion effective action has coefficient
$-\tfrac12\log\det D_m$ near the invertible reference by the fixed
Pfaffian branch.

On $C(|q|+a\mu)<|k|<\delta$ the unsmeared bubble is of homogeneous
degree $-2$. Two external derivatives lower the degree by at most
two by the inverse rule. Every lattice remainder is therefore
bounded by $C|k|^{-3}$ in the quadratic coefficient. Changing the
pin costs at most $C a\mu |k|^{-5}$ there. The third-order Taylor
remainder integrates to at most
$C|q|^3\int_{C(|q|+a\mu)}^\delta r^{-2}dr\le C' q^2$.
A two-background vertex with one propagator has bounded external
derivatives times at most $C|k|^{-2}$. Off the ball the symbols
are gapped. In the innermost ball substitute $k=a k'$ with the pin,
giving a bound $C a^2$ on the bubble and its scaled subtractions.
On a fixed-period mesh the same bound holds for the innermost modes.
In the annulus compare each momentum cell to its integral. The
gradient in physical units is bounded by $C|k'|^{-5}$ for the
logarithmic term, summable at infinity. This proves that the
coefficient is the angular mean below, including the four spin cuts.
A bounded holonomy shift or permutation cover only changes the
bounded comparison term. No decomposition into global plane waves
on a curved physical field is assumed.

Write $u=k/|k|$. With normalized sphere area in four dimensions,
$\langle u_i^2\rangle=1/4$, $\langle u_i^4\rangle=1/8$ and
$\langle u_i^2u_j^2\rangle=1/24$ for distinct axes, by rotation
of the fourth-moment tensor and tracing twice. Factor out
$C_A |k|^{-4}$ in the Maxwell Hessian. The scalar orbital bubble
is the quadratic term of $-4k_1^2/[k^2(k+qe_4)^2]$.
There are four half vectors and one negative complex ghost.
The two off-diagonal spin entries in the vector operator have
squared trace $8q^2 C_A$ and zero cross trace with the orbital part.
The Dirac numerator before its Majorana half is
$4(2k_1^2-k\cdot(k+qe_4))$. Consequently

$$
\begin{aligned}
 \text{gauge and ghost}&=(4/2-1)
 \langle-4u_1^2(4u_4^2-1)\rangle-8/2=-11/3,\\
 \text{Majorana}&=2\langle(2u_1^2-1)(4u_4^2-1)+2u_4^2\rangle
 =2/3,\\
 [g_R^{-2}(\mu)-g_0^{-2}]_{\rm log}
 &=-\frac{3h^\vee}{8\pi^2\ell_L}\log\frac1{a\mu}.
\end{aligned}
$$

The radial factor is $2\pi^2/(2\pi)^4$. In basic units
$g_{\rm bas}=g_0/\sqrt{\ell_L}$, so the coefficient of
$-g_{\rm bas}^3/(16\pi^2)$ in the running derivative is $3h^\vee$.
The values are $3n,3(2n-1),3(n+1),3(2n-2)$ for
$A_{n-1},B_n,C_n,D_n$, and $36,54,90,27,12$ for
$E_6,E_7,E_8,F_4,G_2$. A torus has no adjoint charge and no
such logarithm. It retains its full finite kinetic matrix.
The other scalar readings are the vacuum and the fermion kinetic
coefficient. The relevant Majorana mass has no additive term in
the trivial perturbative sector by the axial law. At zero theta
axis reversal excludes the oriented gauge term in the physical
scalar. The less symmetric intermediate readings are retained in
[extraction](extraction.md).

## Return to the compact functional

At identity output the only zero of the vertical Wilson action
in [the tree slice](fiber.md) is the identity. Every fine winding
can be taken on the prescribed coarse lines for a flat field and
the based tree removes the remaining gauge freedom. Near identity
output the Hessian interval there gives the unique nearby stationary
point. Compactness and the action gap away from this neighborhood on
the fixed box justify expansion of the original integral. In one
orbit of vertical dimension $d_f$, with the Wilson constant removed,
its coefficientwise leading term is

$$
 e^{-S(v_*)/g_0^2}(2\pi g_0^2)^{d_f/2}
 \left(\frac{\mathcal A(v_*)}{\sqrt{\det H_*}}+\mathcal E\right),
 \qquad |\partial^j\mathcal E|\le C_{\rm box}g_0^2,\quad 0\le j\le2 .
$$

Here $\mathcal A$ is the Haar density, collars and complete tagged
Berezin integral with all blocking constants. Taylor expand after
centering and scaling, using positivity along the scaling segment
to dominate the integral remainders by Gaussian moments. Every
first-order term is odd. Derivatives of the centered expansion have
the same domination, with the displayed saddle exponential already
removed. The complementary part is exponentially small on this box.
For several orbits use the product scaling and the sum of their
second-order error bounds.

The vertical Hessian and its derivatives have bounded local moments
by [fiber](fiber.md). Linear and quadratic stationary vertices use
its gapped inverse. A coarse constant Cartan field lifts at zero
momentum with edge angle divided by $b$ before tree fixing.
For small momentum take the low fine alias with the prescribed
edge sums. Its curl costs $C|q|$ and its action gradient $C|q|^2$.
The vertical correction therefore costs $C'|q|^2$, leaving the
Maxwell coefficient unchanged. In a background gauge calculation
use the determinant identity on the entire pinned Hessian, including
the transformed pin and the ghost. The divergence square is
nonnegative. A closed vertical gradient with zero divergence is zero,
and the vertical ghost vanishes at roots, giving the corresponding
cell Poincaré gap. No assertion about a globally unique background
gauge is used. The actual fermion identity is

$$
 c_b^{n_b/2}\operatorname{Pf}(CL_b)\operatorname{Pf}(A_b)
       =\operatorname{Pf}(CD_m).
$$

The lifted factor and the other vertical terms have bounded Maxwell
Taylor coefficients by the weighted inverse estimates. The retained
terms therefore carry exactly the logarithm above up to finite
matching terms. Tags use the full joint formula. This is one-loop
matching. The fixed-box estimate on $\mathcal E$ is not used as a
uniform many-step error bound.
