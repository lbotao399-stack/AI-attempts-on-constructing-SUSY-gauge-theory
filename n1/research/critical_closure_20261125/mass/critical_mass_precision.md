# Exact mass-channel transport, reference resonances, and tuning precision

**Human operator:** Li Botao. **Author:** ChatGPT, GPT-6 Astra Pro,
mass-research agent. **Route:** Wilson–Majorana. **Scope:** a bounded C15/B08
input, not completion of either milestone. Input commit:
`a573a6a4aab8412655530317e6e4fae2dac7e617`.

The notation and normalization are those of
[the original Wilson action](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md),
[the repeated normalized kernel](../../stage30_20261124/wilson/exact_blocking.md#5-exact-repeated-composition),
and [the actual free blocked family](../../stage35_20261124/sources/free_blocked_fermion_family.md).
In particular, $m$ is the dimensionless Wilson mass, $b=3^j$, $j\ge1$, is the
physical blocking factor, $c_b=(1-b^{-1})/2$ is the already fixed contact
covariance, and $D_b$ denotes the actual repeatedly blocked free quadratic
matrix. A mass argument on $D_b$ only records its input mass; it changes no
field normalization. All original sources have the repository's left odd
source convention.

## 1. An allowed thermal flat background with a reducing mass channel

Let every fine period be a multiple of $b$. Take spatial links equal to
the identity. Take temporal links equal to the identity except on the
temporal seam, where the fundamental link is $i\sigma_3$. Every plaquette
is the identity. The adjoint seam is minus the identity on the first two
real color directions. Its product with the antiperiodic spin sign is the
identity on that plane. Consequently all four spinors in those two colors
have covariantly constant site modes:

\[
 T_\mu\lambda=\lambda,\qquad
 D_W(m)\lambda
 =\left[m+4-\sum_{\mu=0}^3
       \left(\frac{1-\gamma_\mu}{2}
                    +\frac{1+\gamma_\mu}{2}\right)\right]\lambda
 =m\lambda .                                                   \tag{1}
\]

Use the coherent flat intermediate history with the same coarse seam at
each scale. This is an allowed history also for the normalized 81-path
gauge kernel: that kernel is positive on every compact link configuration.
Within every cell the forest transport is the identity on the displayed
covariantly constant modes. On unit-normalized constant fine and coarse
modes the coisometry $Q_b$ is the identity between their coefficient
spaces. In particular $Q_b^\dagger Q_b=1$ on these eight directions.
Their orthogonal complements are preserved because the same statement
holds for $Q_b^\dagger$, and $D_W(m)$ is normal on this flat background.
Thus this is a reducing block of the full matrix, not a change of physical
field content. The complementary modes and their complete sources stay in
the exact integral.

## 2. The exact rational mass map

The repeated covariance identity on this block gives, first for $m\ne0$,

\[
 D_b(0;m)^{-1}=c_b+\frac1{bm}
             =\frac{2+(b-1)m}{2bm},
 \qquad
 D_b(0;m)=\frac{2bm}{2+(b-1)m}.                                  \tag{2}
\]

The original physical dilation has already supplied the $1/b$. It may
not be omitted or absorbed into a redefinition of mass. At one step and
under one further exact composition,

\[
 D_3(0;m)=\frac{3m}{1+m},
\]
\[
 \frac{3D_b(0;m)}{1+D_b(0;m)}
 =\frac{6bm}{2+(b-1)m+2bm}
 =\frac{2(3b)m}{2+(3b-1)m}
 =D_{3b}(0;m).                                                  \tag{3}
\]

This checks the recursion using the actual family, without reinserting a
new Wilson stencil. The zero-mass value follows by continuation of the
polynomial density below. The free critical mass is exactly $m=0$.
Nothing in (2) identifies the interacting critical bare mass.

## 3. Full-source polynomial through the reference pole

For clarity diagonalize only the charge form on the reducing eight-mode
space into four canonical skew pairs. This is a change of orthonormal
coordinates with its inherited oriented Berezin measure; no field or mass
normalization is changed. Label one pair by $1,2$. Its original fine
Gaussian in the inherited normalization is $e^{-m\lambda_1\lambda_2}$,
and its oriented integral is

\[
 \int d_C\lambda\,e^{-m\lambda_1\lambda_2}=m,
 \qquad \int d_C\lambda\,\lambda_1\lambda_2=-1.
\]

Retain the two original odd sources $\eta_1,\eta_2$, placed on the left,
and both retained fields $\chi_1,\chi_2$. Direct finite Berezin expansion
of the original repeated kernel gives

\[
\begin{aligned}
 &\int d_C\lambda\,c_b
   \exp\!\left[-\frac{(\chi_1-b^{-1/2}\lambda_1)
                         (\chi_2-b^{-1/2}\lambda_2)}{c_b}
                  -m\lambda_1\lambda_2
                  +\eta_1\lambda_1+\eta_2\lambda_2\right]\\
 &\quad=c_b e^{-\chi_1\chi_2/c_b}
 \left[m+\frac1{bc_b}
       +\left(\eta_1-\frac{b^{-1/2}}{c_b}\chi_2\right)
        \left(\eta_2+\frac{b^{-1/2}}{c_b}\chi_1\right)\right]\\
 &\quad=\frac1b+c_bm-m\chi_1\chi_2+c_b\eta_1\eta_2
       +b^{-1/2}(\eta_1\chi_1+\eta_2\chi_2)
       -\eta_1\eta_2\chi_1\chi_2 .                              \tag{4}
\end{aligned}
\]

Every contact, mean term, original-source coefficient and saturated term
is visible. Multiplying the four even pair polynomials gives the complete
eight-mode polynomial. An arbitrary original source matrix is obtained by
substituting its linear source rows into this identity; complementary rows
are kept in the complementary Gaussian. The coefficientwise identity
therefore retains the full source family.

At the exact mass

\[
                   m=-\frac{2}{b-1},                           \tag{5}
\]

the body of every pair in (4) is zero, whereas its saturated coefficient

\[
 [\eta_1\eta_2\chi_1\chi_2](4)=-1
\]

is unchanged. At zero original sources the whole reducing block is

\[
  \prod_{r=1}^4\left[-m\chi_{2r-1}\chi_{2r}\right]
   =m^4\chi_1\chi_2\cdots\chi_8,
 \qquad
 \int d_C\chi\,(4)^{\otimes4}=m^4 .                            \tag{6}
\]

The fine conditional precision of the collapsed kernel is

\[
 D_W(m)+\frac{2}{b-1}Q_b^\dagger Q_b .                          \tag{7}
\]

It is zero on the eight displayed directions at (5), although the original
$D_W(m)$ is invertible there. For $b=3^j\ge6561$, (5) is inside
$[-1/2592,0)$. All other flat Wilson eigenvalues can vanish at a real mass
in this interval only at $m=0$: vanishing requires every sine to vanish
and the Wilson sum to be $0,2,4,6$ or $8$. The only root in this
interval is zero. The original full Pfaffian at (5) is therefore nonzero.
Its eight zero-mass directions cross in four pairs, so its original
orientation remains positive for this negative interval.

Thus the pole in (2) is the failure of a nonzero-body Gaussian/logarithm
chart for an exactly finite Grassmann density. It is not a pole of the
original physical source functional and does not require changing the
regulator. The exact contact-subtracted covariance, wherever $m\ne0$,

\[
                  D_b(0;m)^{-1}-c_b=\frac1{bm},                 \tag{8}
\]

also distinguishes this reference singularity from a physical massless
pole. Equation (4) has no singularity at (5).
The specified flat history is a pointwise counterexample. No lower bound
on its probability or its neighboring contribution is claimed, and its
zero body need not persist after the full gauge-history integral. The
calculation excludes a uniform nonzero-body Gaussian chart on all such
histories; it does not exclude an integrated or compensated construction.

This differs from the already published
[depth-two massless singular history](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/wilson/intrinsic/iterated_cycle_body.md):
there an intermediate pure gauge average annihilates the massless kernel.
Here all intermediate flat histories are coherent and the exact
negative-mass transport itself makes the body vanish. It also differs from
[exact negative-mass kernels of the original operator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/wilson/mass_root/exact_running_mass_kernels.md):
the original operator in the present example is nonsingular.

## 4. Sharp accuracy needed at the terminal physical resolution

Use the existing signed reference tolerance $1/2592$. The exact set of
real input masses for which (2) is finite and satisfies

\[
                     |D_b(0;m)|\le\frac1{2592}
\]

is

\[
 \boxed{\displaystyle
       -\frac2{5185b-1}\le m\le\frac2{5183b+1}.}                \tag{9}
\]

Indeed on $m>-2/(b-1)$ the denominator in (2) is positive and its
derivative is

\[
 \frac{2b[2+(b-1)m]-2bm(b-1)}{[2+(b-1)m]^2}
       =\frac{4b}{[2+(b-1)m]^2}>0.
\]

Solving the two endpoint equations gives

\[
 5184bm=-2-(b-1)m
       \ \Longrightarrow\ m=-\frac2{5185b-1},
\]
\[
 5184bm=2+(b-1)m
       \ \Longrightarrow\ m=\frac2{5183b+1}.
\]

On the other side of the pole,

\[
 D_b(0;m)=\frac{2b}{b-1}
           \left(1-\frac2{2+(b-1)m}\right)
          >\frac{2b}{b-1}>2,
\]

so there is no second allowed interval. At a fixed terminal physical side
$R=ba$, with the original spacing $a=\ell/N$, (9) requires

\[
 -\frac2{5185RN/\ell-1}\le m
        \le\frac2{5183RN/\ell+1}.                              \tag{10}
\]

These are exact tolerances. The massless condition is stronger. Inverting
(2) gives

\[
       bm=\frac{2D_b(0;m)}{2-(1-b^{-1})D_b(0;m)}.               \tag{11}
\]

Hence $D_b(0;m)\to0$ if and only if $bm\to0$. Since $R$ is fixed,
this is exactly $m/a\to0$, the original physical mass condition.
Boundedness of a terminal reference mass and vanishing physical mass are
different requirements.

For an interacting subtraction, (9) applies only after an actual theorem
has identified its remaining scalar coefficient with the mass coordinate
of the chosen reference and bounded the other interactions. Merely taking
the negative interacting bare mass as the free reference mass does not do
this. In particular the reference pole does not prove that the interacting
critical trajectory passes through any of the discrete masses (5).

## 5. Why a fixed perturbative order cannot certify this accuracy

Take a physical sequence $g_N^2=K/\log N$, $K>0$, with fixed terminal
physical resolution. Suppose a calculation only bounds a residual mass by

\[
                    |m|\le C\left(\frac K{\log N}\right)^p,     \tag{12}
\]

where $p\ge1$ and $C>0$ are fixed. This upper bound does not imply
(9): its right side divided by the smaller endpoint magnitude in (9) is

\[
             \frac{C(5185b-1)}2
                   \left(\frac K{\log N}\right)^p,
\]

which tends to infinity when $b=RN/\ell$. An explicit counterexample to
that implication is $m=C(K/\log N)^p$. It obeys (12), but $bm\to\infty$
and its exact $D_b(0;m)\to2$. The negative choice also leaves (9); its
eventual limit is the same. No nonzero lower bound for an actual
interacting perturbative remainder is being asserted.

If a variable-order estimate with the same constant $C$ were available,
the sufficient symmetric accuracy test would be

\[
 C\left(\frac K{\log N}\right)^p\le\frac2{5185b-1},
\]
\[
 p\log(\log N/K)\ge\log\!\left(\frac{C(5185b-1)}2\right),       \tag{13}
\]

for $\log N>K$. Such uniform control in perturbative order is an
additional, unproved hypothesis. The point of (13) is to state the needed
accuracy, not to propose a justified growing-loop expansion.

For comparison, [the independent one-loop calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/88f1891ae032b842649df4456ab73ad47d77da05/n1/research/wilson_one_loop_mass/README.md)
proves $[g^2]m_{\rm crit}<-9/20$ in infinite-volume perturbation theory.
It supplies the first subtraction and no remainder of strength (9) or
(11). The [signed critical-size normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_anchored_normalization.md)
also keeps an extensive logarithmic cost; it does not assert such a mass
remainder or a cutoff-independent low-source norm.

## 6. Exact recentering is permitted, but its opposite interaction remains

An auxiliary quadratic reference may be recentered without changing any
physical coefficient. At the fine scale this is the pointwise identity

\[
 e^{-\lambda^TC D_W(m)\lambda/2+\eta^TF\lambda}
 =e^{-\lambda^TC D_W(0)\lambda/2}
       e^{-m\lambda^TC\lambda/2+\eta^TF\lambda}.                 \tag{14}
\]

At a later scale, for any complete interaction/source polynomial
$\mathcal P(\chi,\eta;U)$, the corresponding identity is

\[
 e^{-\chi^T C D_b\chi/2}\mathcal P
 =e^{-\chi^TC(D_b+m)\chi/2}
       e^{+m\chi^TC\chi/2}\mathcal P .                          \tag{15}
\]

The same letter $m$ in (15) is the scalar amount moved into that
reference, in the existing current-scale mass units. The two even
quadratic exponents commute, and their sum cancels exactly. Their series
terminate in the full finite Grassmann algebra. Therefore (15) survives
every subsequent normalized kernel, Haar integral, source extraction and
physical contact. There is no determinant factor to discard. Integrating
first and retaining only the shifted quadratic would not be (15).

For a full site with twelve Majorana coordinates the counterterm
exponential contains all degrees $0,2,4,6,8,10,12$. For this site-norm
statement use the original fixed charge matrix, as implemented by
`clifford()` in `stage35_20261124/sources/verify_source_probe.py`.
It is a signed permutation of two canonical skew pairs per color.
Reordering these six pairs is a signed permutation of the original site
coordinates, so it preserves the existing absolute coefficient norm.
No invariance of that norm under a general unitary change of coordinates
is assumed. At the original fermion radius $h_{\rm fine}$ its exact site
norm is

\[
                (1+|m|h_{\rm fine}^2)^6 .                      \tag{16}
\]

At any fixed radius this is a real price; it is not unity merely because
the reference identity is exact. Recentring must be followed by a bound on
the complete compensated interaction in the same norm. If the interacting
coordinate has been matched as required in Section 4, its relevant scalar
remainder must meet (9), and (11) for zero physical mass. The reference gap
alone cannot provide this cancellation or the matching theorem.

### 6.1. The compensator itself fits the actual input norm

Use precisely the unintegrated connected-local-function input class in
[uniform_interacting_compact_component.md, Section 3 and equations (12),(14),(26)](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md).
Its fine fermion radius is $h_{\rm fine}$, its support exponent is
$1024a$, its GOOD budget is $\epsilon_V\le\epsilon_{\rm P}/27$, and
its separate global budget is $B_V\ge1$. The source definition gives
$0<\epsilon_{\rm P}\le1$. These are the existing norm and constants;
no later change of radius is made.

The opposite quadratic in (15), written on the current fine sites, is
$m\sum_x\lambda(x)^TC\lambda(x)/2$. Each site contributes exactly the
six disjoint canonical monomials of the fixed charge matrix, each of
absolute coefficient $|m|$. Each monomial has fine degree two, source
degree zero, and gauge Taylor degree zero. Its actual declared support
is the singleton site. No transport, stationary function, or guard is
needed by this gauge-independent scalar term. A fixed root belongs to
exactly that site's six monomials. Therefore the full rooted norms are
exactly

\[
 \left\|\frac m2\sum_x\lambda(x)^TC\lambda(x)
                \right\|_{{\rm GOOD},1024a}
 =
 \left\|\frac m2\sum_x\lambda(x)^TC\lambda(x)
                \right\|_{{\rm global},1024a}
 =6|m|h_{\rm fine}^2e^{1024a}.                                  \tag{17}
\]

Equality of the two norms follows from complete gauge independence,
including on the original guarded contour neighborhood. In particular

\[
 |m|\le\frac{\epsilon_{\rm P}}
                 {162h_{\rm fine}^2e^{1024a}}
 \quad\Longrightarrow\quad
 6|m|h_{\rm fine}^2e^{1024a}
       \le\frac{\epsilon_{\rm P}}{27}
       \le\frac1{27}\le B_V.                                   \tag{18}
\]

Thus this compensator alone belongs to the actual complete input class
with $\epsilon_V=\epsilon_{\rm P}/27$ and the same global cap. This is
a bound on the connected interaction in the exponent, as required by
that class; (16) separately accounts for its full finite Grassmann
exponential. If other interactions are present, their norms and (17)
must fit the total budget together. The remaining physical interaction,
its external-source terms, and their scale-uniform iteration have not
been bounded by (18).

## 7. Result and remaining physical theorem

Proved here: the exact scalar mass transport and its sharp endpoint
interval; an allowed full-field flat history with a spurious conditional
reference pole and a finite nonzero physical functional; the complete
source polynomial through that pole; the precise insufficiency of a
fixed-order error bound; and exact recentering with all opposite
counterterms, sources and contacts, including the exact complete input
norm of its scalar singleton compensator.

Not proved: existence, uniqueness, or universality of an interacting
critical mass; equivalence of a chosen Ward root with the scalar
coefficient of the whole effective action; a uniform physical-source
normalization at that root; or output-to-next-input closure. The new
calculation specifies the exact free-reference mass-coordinate budget
that a proposed matching and closure proof must address.
It changes neither milestone scores nor regulator route.

The accompanying `verify_mass_precision.py` checks rational mass-map
composition and inversion, all endpoint inequalities, the full eight-mode
Berezin polynomial including its saturation, and the exact recentering
norm. The executed finite checks are not a proof of the unproved
interacting estimates.
