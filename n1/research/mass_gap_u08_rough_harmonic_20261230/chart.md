# The physical chart and the statement

All references in this contribution use the scientific input
[bf1fc8d600f282d089bb75d92d6d8278dd0e27a3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3).
Sections below refer to this page unless linked.

## 1. Regulator and coordinates

Use the positive sea of
[Measure §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/overlap_adjoint_20261205/measure_and_chiral.md),
the actual [plaquette weight §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/overlap_adjoint_20261205/gauge_weight.md),
[all four AP spin seams](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md)
and [Start §2 (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/start.md).
There is one adjoint $SU(2)$ Majorana field on a periodic gauge box.
Write $d$ for the fixed physical side, $n=d/a$ for the number of sites
per side, $V=n^4$ and $\beta$ for the microscopic Wilson coefficient.
All norms on sites use counting measure. Use the half overlap

$$
 D=(I+\Gamma\,\mathrm{sign}(H_W))/2,\qquad
 A=mI+(1-m)D,\qquad K=(1-D)A^{-1},\qquad m=a\rho>0.
$$

Take $0<\rho\le1$ and $a$ sufficiently small. The full density on
normalized link Haar measure is $g p_m$ with

$$
 g=\prod_{\square} e^{(\beta/2)\operatorname{ReTr} U_\square}
       \chi(U_\square),\qquad p_m=|\det_{\mathbb C} A|^{1/2}.
$$

Here $\chi$ is the original, unrescaled, smooth positive-type convolution
collar. This modulus uses the original positive orientation. In particular
there is only one Pfaffian factor. Condition on the physical links
before averaging over the original auxiliary probability kernels.

Let $T=i\sigma_3$ and $\theta^0_\mu=\pi/(2d)$ for $\mu=1,\ldots,4$.
In a fixed frame use the four-parameter family

$$
 U_\mu(x;t,\theta)=
 \exp\!\big(a(\theta^0_\mu+\theta_\mu)T\big)\exp(t B_\mu(x)),\quad
 B_\mu(x)\in\mathfrak{su}(2),\quad 0\le t\le1.
$$

The residual $B$ is dimensionless and is held fixed along the fibre.
The measured field has $t=1$. The interpolation is for estimates only.
Use fundamental operator norms and suppose

$$
 \left(\sum_{x,\mu}\|B_\mu(x)\|^4\right)^{1/4}\le\eta. \tag{1}
$$

There is no smoothness or Fourier moment hypothesis on $B$. This
includes all $\|B\|_\infty\le a\zeta$ at $\eta=4^{1/4}d\zeta$,
including the [helical example, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet107_20261230/U08-U09-actual-rough-small-amplitude-harmonic-fibre-log-score-counterexample-helical-residual-dec30.md).
It also permits, for example, two residuals of fixed sufficiently small
norm at arbitrarily chosen links and zero elsewhere, even as $a\to0$.

Choose the outer angular domain about zero so the free rank-eight
cluster in §2 below has a fixed separating circle in units of $a$.
Take closed boxes $I\subset\operatorname{int} J$ around zero with
positive margin, in a ball strictly inside that domain. The fixed
real-linear change to quaternionic coordinates in the low block
determines a ball on which to apply the volume theorem. Shrink $I,J$
once so their images are strictly inside it. Fix this geometry first,
then take $\eta\le\eta_0(d)$ sufficiently small and finally $a$
sufficiently small. The constants below can depend on this geometry,
the regulator and the fixed period. They are independent of $B,n,\rho$
and $\beta$ in the stated ranges.

Left multiplication by a common Cartan element in each of the four
directions acts freely on the product of link groups. To see the
measure explicitly, pick one link per direction and disintegrate
each of the four selected Haar factors along its left Cartan cosets,
using a measurable section. Rotate all other links in that direction
back by the selected phase. Their product Haar law is unchanged.
The four phases are uniform over their circles and independent of
the residual Haar variables. Changing the origin of each phase by a
measurable residual-dependent offset leaves that assertion intact.
On a box without wrap, $d\theta$ has just the fixed factor
$(a/(2\pi))^4$ from the four normalized phases. Use that same
factor in both integrals. This permits a choice of residual representative
satisfying (1) when there is one. In particular we never condition on
an angular sublevel and then reuse the unconditioned angular law.

## 2. Flat reference

For the [centered AP toron, items 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/post100_actual_physical_source99_20261230/U08-U09-actual-original-AP-flat-toron-first-order-fine-gauge-response-and-conditional-harmonic-scale-dec30.md)
a Fourier grid point has coordinates $(2j_\mu+1)\pi/n$. Its effective
momentum $p$ is shifted by the charge times
$\pi/n+2a\theta_\mu$ in each direction, for charges $0,+1,-1$.
The shift is taken modulo $2\pi$. The [Wilson symbol](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/mass_gap_u04_actual_ward_gram_20261230/free.md)
has scalar part $v=-1+\sum_\mu(1-\cos p_\mu)$ and vector part
$i\sum_\mu\gamma_\mu\sin p_\mu$. Thus

$$
 H_W^2=(v^2+\textstyle\sum_\mu\sin^2 p_\mu)I=:b(p)^2 I,
 \qquad c(p)^2=\tfrac12(1+v/b(p))
$$

for the squared height of $D$. Here $b^2\ge1$,
$c(p)\asymp |p|$ using shortest distance to zero, and $c^2$ is
smooth and periodic. Indeed at zero $c^2=|p|^2/4+O(|p|^4)$,
and at any other corner $v>0$. Write $D_0,A_0$ for the $t=0$
operators at the same angle.

Let $F$ consist of the full spin block at the single cancelling grid
point of **each** charged colour. Use $F$ also for its orthogonal
projection, independent of $\theta$. For a sufficiently small domain
the heights there are $\le c_*a/2$ while the other heights are
$\ge 2c_*a$, with $c_*>0$. Indeed the neutral grid is shifted by a
half step and the other charged grid points by at least one step
before the small displacement. Write $Q=1-F$. The circle
$|z|=c_*a$ separates the two spectra of the normal $D_0$.
The Wilson gap persists uniformly along the interpolation by (1),
since each hop changes by $O(\eta)$ and there are only eight.
Each plaquette has chord $O(\eta)$ by telescoping from a commuting
flat product. Hence the collar stays strictly positive as well.

## 3. Fibre theorem

Let $P$ denote the moving spectral projection of the massless $D$
inside the same circle. It has complex rank eight. Write
$p_m=p_{\rm high}p_{\rm low}$ using the two invariant subspaces,
$w=g p_{\rm high}$, and set

$$
 Z_B=\int_J w p_{\rm low}\,d\theta,\quad
 L=1+\log n,\quad M=1+\beta+\log n,\quad
 \alpha=C_0(\eta+a),\qquad r=c_0 M^{-1/2}.
$$

The constants $c_0>0$ and $C_0$ are fixed below. For all such residuals

$$
 \|\nabla_\theta^2\log w\|\le C\left(L+(1+\beta)\eta^2\right),
 \qquad
 Z_B\ge c\,w(\theta_0)a^4 r^8\quad(\theta_0\in I). \tag{2}
$$

For $\rho\le u\le u_0$ with $u_0$ fixed sufficiently small, let
$S_u\subset I$ be the event that at least one massless height
is $\le au$. Write $\langle X\rangle_B$ for $Z_B^{-1}$ times the
integral over $J$ against $w p_{\rm low}$ of the conditional expectation
of $X$ at that field. Then

$$
 |S_u|\le C u^2(\alpha+u)^2,\qquad
 \langle 1_{S_u}\rangle_B\le C M^4 u^4(\alpha+u)^4. \tag{3}
$$

Use four retained rows of squared counting norm at most $a b_0$,
uniformly in the conditional draws. If $Y_2$ is the sum of absolute
products of the two physical lines over all pairs of whole heights,
with arbitrary joint coefficient mask of modulus at most one, then

$$
 \langle Y_2 1_{S_u}\rangle_B\le
 C M^4 b_0^2 u^2(\alpha+u)^4. \tag{4}
$$

For the precise source, the leakage consequence and a grouped
higher-degree extension see [readings](readings.md). In particular
on a fixed plateau $b_0=C/\beta$ for the fixed adapted labels of
[packet 108](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet108_20261230/U08-U09-actual-one-retained-pair-source-weighted-ultrasoft-localization-and-critical-two-pair-threshold-dec30.md) and $u=K_0\rho$ for fixed
$K_0\ge1$ give a vanishing estimate. All bounds use $Z_B$ for
the original unmarked weight. Only complete enlarged fibres enter.

## 4. Why the conditional statement matters

The [earlier volume argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet107_20261230/U08-U09-actual-positive-sea-smooth-global-plaquette-chart-exponentially-negligible-vacuum-floor-dec30.md)
already makes the global sup-small chart negligible in the full law.
Even (1) is globally rare on the original plateau. Indeed if
$r_\square=\|U_\square-1\|$, telescoping and bounded face incidence
give $\sum_\square r_\square^4\le C\eta^4$. Among the $V/4$ disjoint
faces in that paper at most $C\eta^4/a^2=o(V)$ can have
$r_\square>\sqrt a$. Consequently at least $V/8$ of them have
$r_\square\le\sqrt a$ at late cutoffs. A union bound over at most
$2^{V/4}$ subsets and the independent product-Haar face estimate
give an upper bound $2^{V/4}(C a^{3/2})^{V/8}$ for the raw Haar
volume. Applying the same vacuum lower bound in §2 of that paper
costs at most $\exp(6V\log\beta+CV)$, which preserves exponential
decay at scale $V\log(1/a)$ on this plateau.

Such an unconditional volume estimate says nothing about the angular
distribution **within one** rare fibre. Equations (2)–(4) compare the
two integrals on that same fibre, even if its density has an
arbitrarily steep first derivative along the cutoff sequence. They
leave typical microscopic rough fields outside the proven regime.
