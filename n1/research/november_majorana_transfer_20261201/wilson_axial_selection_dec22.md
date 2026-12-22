# A measured additive mass on the signed Wilson sequence

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana at B08.4,
B08.5, C14 and C18. Human operator Li Botao. OpenAI Codex GPT-6
/root, 22 December 2026 UTC. Input main
**e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

## 1. Which source is measured

Keep the [original problem](wilson_ward_physical_dec22.md) on every
required $N$ with time $t=N/3$ and $g^2=1/\log N$. Keep the two
outer sheets and both orientations of the [measured patch (1)](wilson_measured_patch_dec22.md).
In particular the spatial profile is $N^{-3/2}/g$ on each sheet.
A simultaneous spatial average of the interior insertion permits
the same point probe and full spatial sink by translation. The two
outer marks retain both temporal placements and all four outputs.

Use the [axial change of variables (9)](../stage30_20261124/wilson/axial_mass/center_axial_law.md)
with its Wilson term $R$ and skew kinetic term $K$. The part of
the action variation after the explicit kinetic commutator is
$$
             {\rm i}\lambda^T C\gamma_5
                         \left(m\alpha+\tfrac12\{R,\alpha\}\right)\lambda .
                                                                         \tag{1}
$$
The commutator $[K,\alpha]$ belongs to the current term in that
identity. We evaluate (1). In particular the following zero tests
the axial **breaking contact**, not a full divergence identity.

Take the twelve columns $\psi$ and the local axial parameter $\alpha$
of [axial symbol (1)–(2)](wilson_axial_symbol_dec22.md), retaining
the whole color trace and four-spinor matrix.
Use two of the original equation rows
$\psi^T C D_W(m)\lambda$ following (1), with the prescribed subtraction
of their mutual contact. At fixed links and for any additional word
whose ordinary gluino positions miss the support of $\psi$, the exact
contraction of (1) with those equations, before color tracing, is
$$
      -2{\rm i}\,C\gamma_5\,\psi^\dagger
                         \left(m\alpha+\tfrac12\{R,\alpha\}\right)\psi
                                                                         \tag{2}
$$
times the undivided integral of the additional word. The charge
matrix on the right acts on the origin fiber. In particular (2)
applies with either physical outer history once the patch is
separated from it.

Indeed use [the equation identity (3)–(6)](wilson_equation_distributions_dec07.md)
**3e30c28545f76b2563ca8681e35fe39fafca7275**
and [ordered partners (3)](wilson_critical_products_dec21.md)
**a71f928510b93ca042d71b72a31e3ead6c82b118**. The coefficient
$\psi^T C$ on each equation gives the pairing $\psi^T$ with the
ordinary fields. The sign for two partners following a bilinear
is $(-1)^{4+1}=-1$, and the two orders give twice the skew form.
The factor $C\gamma_5$ is skew by $\gamma_5^T C=C\gamma_5$.
For the [fixed Euclidean frame (2)](../continuum_20261124/all_slab_majorana_transfer.md),
$\gamma_\mu^T C\gamma_5=C\gamma_5\gamma_\mu$. Since the adjoint
shifts including their seam signs are real,
$D_0^T C\gamma_5=C\gamma_5 D_0^\dagger$ and
$(D_0^\dagger)^T C\gamma_5=C\gamma_5 D_0$ for $D_0=D_W(0)$.
Thus $(D_0^\dagger D_0)^T C\gamma_5=C\gamma_5 D_0^\dagger D_0$.
The starting transports are real on color and scalar on spin, so
$\psi^T C\gamma_5=C\gamma_5\psi^\dagger$. This proves (2), including
all collisions and singular fields. The subtraction removes only the
specified equation–equation pairing. The two outer fermions remain
integrated in their original order.

## 2. Uniform reading between the currents

Write $\mathcal I(O)$ for the first term inside the absolute value
in measured patch (1), with the insertion $O$ at the middle of
either arc. Use integer separations $t-1,t,t+1$. At a fixed support
take the smallest symmetric enclosing slab, adding blanks as needed
to put the middle within half a time step of the arc center. Thus
the exponents there are bounded at fixed $r$, with integer gaps to
the outer sheets. For the estimates one may also take either mixed
polarization, the two neighboring clocks on opposite ends at their
common mean, or the unmarked expectation in the signed thermal
vacuum. In the last case $\mathcal I(1)=D_1=D_2=1$. Otherwise
$\mathcal I(1)=\langle\Psi_1,\Psi_2\rangle_2$, $D_i=\|\Psi_i\|_2$.
Apply the functional entrywise. Let $\|\cdot\|$ denote the
Hilbert–Schmidt norm in the four spin components.

With $\mathcal R_r,\mathcal M_r$ as in axial symbol (2), define
the centered spin matrix
$$
                    Y_r=\mathcal R_r/g^2-3r^4\alpha_*\,1 .
$$
The coefficient $\alpha_*=2G_0+4I_W$ uses precisely the original
[one-loop integrals](../wilson_one_loop_mass/README.md).
For a common integer sequence $r_N\to\infty$ with
$r_N^2/N\to0$, uniformly for $r_N/2\le r\le r_N$ integral, all
$|m|\le1/2592$ and all the indicated readings, we obtain
$$
 \boxed{\begin{aligned}
 \|\mathcal I(\mathcal M_r)-3r^4\mathcal I(1)\,1\|
                &\le 2 r^{-1/4} r^4 D_1D_2,\\
 \|\mathcal I(Y_r)\| &\le 2 r^{-1/4} r^4 D_1D_2,\\
 |\mathcal I(\operatorname{tr}_{\rm spin}Y_r^\dagger Y_r)|
                &\le 2 r^{-1/2} r^8 D_1D_2 .
 \end{aligned}}                                                       \tag{3}
$$
The last line is a signed insertion bound. It makes no assertion of
positivity for the full history. The first two estimates imply
$$
 \left\|\mathcal I(m\mathcal M_r+\mathcal R_r)
            -3r^4(m+\alpha_*g^2)\mathcal I(1)\,1\right\|
       \le 2 r^{15/4} (|m|+g^2) D_1D_2 .                             \tag{4}
$$
The errors are uniform even when the outer signals vanish faster
than any inverse power. The profile size is allowed to grow slowly.

Here is the passage from the compact measure. Fix $r$ first and
work in a coordinate tree frame in the lifted box. Every remaining
link is a closed path in that frame. In a contractible lattice box
it is a product of conjugates of elementary faces or their reverses:
reduce the path by interchanging neighboring perpendicular steps
and cancelling reversed steps. The interchanges insert the square
boundaries with their ordered prefix transports. Thus a link minus
identity is a finite sum of bounded path coefficients times face
differences. The identity holds on all links.

More explicitly, write each tree link variable in that frame as
$q_0 1-{\rm i}\boldsymbol q\cdot\sigma$. In a polynomial expansion
at identity replace $q_0-1$ by minus half the squared quaternion
chord, exactly. The coefficients linear in the independent imaginary
coordinates vanish in both traced matrices by (3) of axial symbol.
Consequently $\mathcal R_r/g^2$ and $(\mathcal M_r-3r^4 1)/g^2$
are finite sums of polynomials of the allowed patch class. To see
this, use the path telescoping twice and divide the two selected
differences by $g$, using $1/g=\sqrt\beta/2$. Other differences
can remain unscaled. Every contraction is invariant at the root
or can be Haar averaged there without changing the reading.
The same expansion works for the product in (3). There is no
Taylor remainder estimate against an absolute Pfaffian measure.

By measured patch (1), or [vacuum patch (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
the limiting scalar multiplying $\mathcal I(1)$ is the Gaussian
expectation of the corresponding leading coefficient. Indeed products
with extra unscaled differences vanish in that evaluation. The face
Gaussian is the linear curl of the link Gaussian in axial symbol:
in midpoint coordinates the covariance of the curl of
$\Pi/\hat q^2$ is the orthogonal curl projection. This agrees with
the four-dimensional patch law because $g=2/\sqrt\beta$. Its
periodic kernel converges on each fixed patch by Riemann sums of
a bounded symbol continuous away from the origin, with the constant
mode omitted. In particular the product uses the **same** Gaussian
field twice. Apply axial symbol (4) and scalar Gaussian
Cauchy–Schwarz. For fixed $r$ the upper limits of the three left
sides of (3), divided respectively by $r^4D_1D_2,r^4D_1D_2,r^8D_1D_2$,
are at most $0,C r^{-1/2},C r^{-1}$. The signed error has already
been taken before this use of Gaussian positivity.

## 3. One selection on the original cutoff sequence

For each large fixed $R_0$, all integers $R_0/2\le r\le R_0$
therefore pass (3) eventually with the factor two on each
right side replaced by one. The same conclusion holds for all choices of
the middle time within the stated rounding. One can select the
largest passing $R_0\le N^{1/8}$, rejecting slabs that touch
the outer clovers. To avoid any equality decision one can
use the following finite test.

For all three comparisons move the right factor $D_1D_2$ to
the left by comparison of **squares**, without division. Include
the condition $D_i^2\ge e^{-N^2}$ for each unit outer list.
At fixed $N$, $D_i^2$ and the inserted readings at the integer
placements are ratios of finite gauge–Berezin integrals with
positive common denominator $Z_N$. On the mass cap and the compact
unit spheres these functions are computable uniformly. Indeed
integrate each coefficient after the finite Grassmann expansion.
The remaining link polynomials times the gauge exponential have
effective uniform bounds and the exponential admits a uniform
Taylor error bound on the compact links. Product Haar moments
are polynomial moments on the unit three-sphere. The denominator
has a positive minimum by the thermal transfer, so interval
refinement eventually finds a positive lower bound for it.
A finite net and polynomial derivative bounds, or real polynomial
optimization after approximating the finitely many coefficients,
enclose the maxima of the squared differences between the two
sides in the sense $\mathrm{LHS}^2-\mathrm{RHS}^2$. The constants
$G_0,I_W$ can also be enclosed by deleting a momentum ball of
radius $\epsilon$, at cost $C\epsilon^2$ by $F\ge\hat q^2$.

Use constant $3/2$ in the comparisons and enclose each maximum
and each minimum signal to width $e^{-4N^2}$. Admit a candidate
only with certified negative maxima and strict signal lower bounds.
By [threshold (3)](wilson_current_threshold_dec12.md) all the
squared signals exceed $e^{-C N}$ eventually, including both
orientations since taking adjoints preserves the norm. Thus every
large fixed candidate passes for all sufficiently large $N$:
the slack in the squared comparisons is at least $c_{R_0}e^{-2CN}$.
This proves $r_N\to\infty$ for the largest certified candidate.
No efficient runtime is claimed. If none passes, take a fixed
regular mass in the cap by the search below and omit the auxiliary
reading at that cutoff. There are only finitely many such cutoffs.

Use the **full** sum of electric and magnetic sheets in each of
the four output positions and its adjoint at the original
$t=N/3$. Write $B_N(O)$ for the real part of the sum of the
four diagonal readings of $\operatorname{tr}_{\rm spin}O$, with
each sheet paired with itself on the short arc. Use precisely
the common $r=r_N$ of (3). Homogeneity extends the bounds from
unit lists to these full sheets. The sum of their squared norms
is positive. Since $|\operatorname{tr}_{\rm spin}A|\le2\|A\|$,
(3) shows
$$
 \begin{aligned}
 B_N(\mathcal M_r)&\ge (12-4r^{-1/4})r^4
                      \sum_{i\ {\rm outputs}}D_i^2>0,\\
 \left|\frac{B_N(m\mathcal M_r+\mathcal R_r)}
                   {B_N(\mathcal M_r)}-m-\alpha_*g^2\right|
       &\le \frac{4(1+\alpha_*)r^{-1/4}}{12-4r^{-1/4}}\,g^2 .
 \end{aligned}                                                       \tag{5}
$$
Here $D_i$ in this display is the norm of the $i$th full sheet
column. All insertions are at the specified same physical coupling.
For sufficiently large $N$ the two masses
$(-\alpha_*\pm 2(1+\alpha_*)r^{-1/4})g^2$ lie inside the cap.
Their measured contacts have opposite strict signs by (5).
Continuity in $m$ gives a zero of this contact between them.

In particular there exist rational masses $m_N$ in that interval
with **all** of
$$
 \boxed{\begin{aligned}
 &\widehat\delta_t(m_N)\ne0,\qquad
   N\left|\frac{B_N(m_N\mathcal M_r+\mathcal R_r)}
                    {B_N(\mathcal M_r)}\right|<N^{-1},\\
 & |m_N+\alpha_*g^2|
     \le \frac{4(1+\alpha_*)r^{-1/4}}{12-4r^{-1/4}}\,g^2+N^{-2},\\
 & \sup_{\substack{r_N/2\le l\le r_N\\ {\rm readings\ in\ (3)}}}
    \frac{\|\mathcal I(m_N\mathcal M_l+\mathcal R_l)\|}
                   {l^4 g^2 D_1D_2}\longrightarrow0 .
 \end{aligned}}                                                       \tag{6}
$$
Indeed the small-contact set is open and nonempty. The original
determinant $\widehat\delta_t$ is a nonzero polynomial by the
[original degree and leading terms](wilson_hopping_arc_dec13.md).
Avoid its finitely many real zeros, including all common zeros.
Dovetail rational trials with strict interval certificates for
the two tests. For finite prefix handling use the displayed
endpoint sign and cap tests with interval slack, or directly check
that $r_N$ exceeds a fixed threshold and the two endpoints are
strictly inside the cap. When that test fails choose a rational
regular point in the cap by the same polynomial argument, without
the small-contact requirement. One may use the elementary bound
$0<\alpha_*<10$ from $\hat q^2\ge4|q|^2/\pi^2$ and integration
over the enclosing radius-$2\pi$ ball to implement a sufficient
cap test. The second line follows from (5), and the last from (4)
and $|\mathcal I(1)|\le D_1D_2$. On this sequence
$\kappa_N=1/[2(4+m_N)]$ has
$(\kappa_N-1/8)/g^2\to\alpha_*/32$ by direct subtraction.

If location inside the [moving endpoint interval (1)](wilson_moving_endpoint_dec21.md)
is required, one can instead take regular rational points
$|m_N+\alpha_*g^2|<N^{-3}$. They satisfy the last line of (6)
by (4). The first line's small-contact rate is not proved for that
second choice. Conversely the location bound in (6) does not
resolve the finer moving interval.

## 4. Remaining physical comparison

The two equations in (2) have used both ordinary fields of the
axial breaking term. The signed reading multiplies the original
two-current history by a local spin matrix. The observable has
an actual measured additive coefficient and one sequence for all
the tests in (3). The supersymmetry numerator $P_t$ instead uses
two independent histories and the centered electric derivative.
The ratio in (5) is not $P_t/\widehat\delta_t$. Regularity in (6)
does not control the size of that latter quotient. In particular
the result does not yet prove $N|P_t/\widehat\delta_t|\to0$,
the complete B08.4 trajectory or coincidence of the two mass
prescriptions in physical units.

[Exact checks](check_wilson_axial_selection_dec22.py) expand the ordered
exterior products directly, including nonzero saturated complements
on singular matrices, and check the rational sign and selection
budgets. They make no estimate on the large-volume quotient.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
