# One sea, the three physical readings and the residual pressure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use [Start §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/start.md), [Selection §§1–4](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
and [Ward §§1–6](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) with all their hypotheses. The
question here is [the review §3](../mass_gap_d01_vanishing_sea_mass_20261229/PEER_SCOPE.md).
Write $a=a_N$ and use $N$ for the increasing schedule,
$n$ for the corresponding original depth and $l$ for the
original fixed ratio. Both descriptions have **the same**
physical lattice and gauge coefficient, by
[Common (1)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md). The ratio $L$ and
the small exponent $\theta$ below refer to the terminal
plateau of Start. Keep the onset construction there.

## 1. Taking the conditions together

Use the **mass-independent** scheme. Fix the target $x_*$,
the rational distance, the smooth test, all gauge tests,
wave and field normalizations as in Start and Ward. Choose the
bare plaquette coefficient by (3)–(6),(8) of
[Trajectory](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) with
[the four spin signs](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
In particular the finite side dependence permitted after (8)
is retained. This choice solves the relevant and marginal
recursion at the reference. Keep the same auxiliary maps,
time order and center convention. At **every** admitted
$(d,N)$ the physical action and normalization use

$$
 D_m=m+(1-m)D,\quad
 m=a\rho,\qquad \rho=L^{-\lceil\sqrt{u}\rceil},\qquad
 u=\lceil N^\theta\rceil .
$$

The links are periodic, gluinos antiperiodic in each of four
directions, with one adjoint Majorana field, the original collar,
positive Berezin exponent, angle zero and trivial imposed center.
Every level below the bare level uses the very same mass via
its propagated insertions. There is only one gauge measure
before the Pfaffian, and one physical $\mathcal Z_m$ afterwards.
The exact-zero fit is a calculation of reference parameters.
In particular it is not used to replace the fermion determinant
in the observable. See [Source (1)–(3)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) for the
oriented polynomial including the entire kernel and all its contacts.

Here and below $P_N$ may change from line to line and denotes a
fixed polynomial in $1+N$ on a fixed terminal plateau, at fixed
period and fixed physical data. For losses $E_N$ as in
[Transport (1)](../mass_gap_d01_vanishing_sea_mass_20261229/transport.md) we have
$E_N\le C_\epsilon\exp(C_\epsilon N^\epsilon)$ for each
$\epsilon>0$. Products of finitely many such losses are allowed.
We use $n\le C(1+N)$ on each plateau after its onset. The index
of the plateau and the earlier ratios are then fixed.
In particular $\rho E_N\to0$. This last assertion would not follow
from an $a^{-\epsilon}$ bound for every fixed $\epsilon>0$.

The three residuals refer to the *actual* logarithm and physical
Ward reading. Put $U=m/b_n$, with
$b_n=a_0^1 l^{-4n}c_{n,0}$ of
[Scalar (2)–(3)](../overlap_adjoint_20261205/overlap_charged_scalar_dec25.md).
[Log (1)](../overlap_adjoint_20261205/overlap_window_log_dec25.md) gives $U\le C(1+n)\rho$.
The gauge and wave readings of
[Refit §§1–2](../overlap_adjoint_20261205/overlap_charged_refit_dec25.md) are precisely
$F_g(0,0,U)$ and $F_f(0,0,U)$ in those coordinates. The two
zeros mean **no displacement** of the massless target and
**no further change** of the last wave. At the physical gauge
momentum $2\pi e_0$ and the wave momenta $\pm\pi(1,1,1,1)$
subtract the original prescribed data, with the specialization
of [Criterion §2](../overlap_adjoint_20261205/overlap_spin_criterion_dec25.md). Both functions
vanish at $U=0$, are even and have bounded second derivatives
on a smaller disk, by the proof of Refit (2)–(3). Hence

$$
 |F_g(0,0,U)|+|F_f(0,0,U)|\le C(1+n)^2\rho^2 .
 \tag{1}
$$

The argument uses the anchored link Hessian of the marked
logarithm, never its extensive constant. It is also possible
to compare the size of the parameter mismatch directly. The
exact kinetic refit at this $U$ would displace both reference
coordinates by at most $2K^2|U|^2$. By Trajectory (6) its change
of the inverse bare gauge coupling would be at most
$(400/399)2K^2|U|^2$. We do **not** make that displacement. In
particular no estimate of the variation of a macroscopic gauge
density under a change of the bare coupling is used.

For the third condition [Ward (1)](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) uses the very
same $D_m$, central differences, defect, two distances and
chosen weight. With its bars denoting the stated physical
rescaling, at both distances
$$
 |\bar\delta(m)|^{-1}\le E_N,\qquad
 |\mathfrak m(m)/a|\le E_N\rho,\qquad
 |\mu_0(m)/a_0^1|\le C(1+n)\rho .                                  \tag{2}
$$
The last symbol is the signed soft coefficient in the full local
logarithm. In fact on the common smaller real disk it is between
$|U|/2$ and $3|U|/2$ in absolute physical units, by
[Ball (5)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md). This uses all induced terms.
The quotient is used only where the determinant is nonzero.
All parameter and source derivatives of the finite law still
use the original normalized response, in particular the
vacuum derivative and the derivatives of the conversion factors
in [Local mass (6)](../overlap_adjoint_20261205/local_mass_spurion_full_sources.md).
The wrong-charge entries $c_1,s_2,\tau_2$ are zero at the
reference and obey the physical-unit continuity estimate of
Ward §2 on this segment. We do not set them to zero at $m>0$.

Thus the renormalization conditions on the common sequence
are the exact reference conditions and (1)–(2) as **limits**
of the physical readings. They include the same prescribed
output coupling. This uses the controlled-residual option of
[B08 §§3–4](../../milestones/B08_refinement_1_1.md).
A cutoff by cutoff zero of the massive Ward fit is not claimed.

## 2. Uniformity through the ultraviolet steps

On the original fixed schedule use the full series in
[Ball §§1–3](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md) on the unchanged
unmarked recursion. In particular every first derivative in
the mass has the actual transport Scalar (2). At level $j$,
per root, the linear term in the mass has size at most
$$
 C m l^{4(n-j)}\|C_{n,j}^{-1}\|
      \le C (1+n)\rho\,a_j^1
$$
by [Charged transport (4)](../overlap_adjoint_20261205/overlap_charged_transport_dec25.md)
and Log (1). These bounds hold also for either component of
the signed mass vector separately. For the higher coefficients
use Ball (2) in its mass-only specialization. The label radius
there at $j$ is multiplied by $l^{7j/10}$. On a smaller disk
the sum of the terms with at least two mass arguments, including
the scalar **of that step per root**, costs at most
$$
             C|U|^2 l^{-(14/10+1/25)j}.
$$
The constants absorb the fixed initial units. In particular
the signed soft coefficient divided by $a_j^1$ is $O(|U|+|U|^2)$
**at every level**, including the two ends. Degree one has no
scalar. Charged parity makes the neutral displacement start
at degree two. These estimates in the regular six-derivative
and exceptional value norms give reentry with the reserved
radii of Ball, using the same tests and their actual indicator
corrections. The cover summability and the distance bound in
[(L) of AP Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) follow with
an enlarged constant from the same weighted norms. In
particular a polynomial number of roots times a cover tail at
a fixed positive physical distance is still summable. The
microscopic matrix is a linear combination of the original
local matrix and the identity. Its uniform locality at the
endpoint needs no resolvent gap of $D$.

On the increasing schedule use [Analytic (2)–(4)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
on the retained interval. The increments have norm at most
$P_N\rho a_j$ and the extracted numbers per root at most
$P_N\rho^2 a_j^2$. To include any lower levels first stop at
one fixed admissible $s$ and continue through the finitely
many original lower operations with their own norms. The
mass increment at entry tends to zero, so these operations
use their original open margins. Equivalently take the
finite composition of the locally convergent array maps on
a smaller neighborhood of the unmarked arrays. The bounds on
the unmarked arrays and the reserved margins are uniform at
these fixed levels by Common and
[Integration §§2–3](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
Only a finite constant depending on $s,d$ is used there.

## 3. The denominator at every stop

For the original schedule write $u_j$ for the massless number
at stop $j$ of [Radius §2](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md) and $b_j^*$
for the sum of the new pure mass numbers through this stop,
with $b_n^*=0$. Use the same mask compensation as Ball. Set
$R_j(m)=e^{-u_j-b_j^*}\mathcal Z_m$. At stop zero, for each
fixed selected period,
$$
 |R_0(m)-R_0(0)|\le C_d |U|,\qquad
 R_0(0)\ge e^{-w_0V_0}.
$$
Indeed the residual vacuum is analytic and bounded on the
fixed disk of Ball §4 before division. Use its Cauchy estimate
and [Target (2)](../overlap_adjoint_20261205/overlap_division_target_dec24.md). Both numbers are
positive on the real segment. Increase the onset so that
$|\log(R_0(m)/R_0(0))|\le1$. At **every** $0\le j\le n$,
$$
 \left|\log\frac{R_j(m)}{R_j(0)}\right|
 \le 1+C |U|^2\sum_{0\le i<j} V_i l^{-36 i/25}.                     \tag{3}
$$
Indeed only the steps strictly below the stop remain when one
subtracts the two extracted exponents. Thus in pressure units
the additional cost is bounded by
$V_j^{-1}+C |U|^2/(l^4-1)$, in addition to Radius (2).
The extensive exponent passed by the upper steps may be huge.

The identical subtraction of stops works above $s$ on the
increasing schedule, starting with [Analytic (4)–(5)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
and [Common (3)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md). The cost divided
by $V_j$ is at most $1/V_j+C P_N\rho^2\sup_{i\ge s} a_i^2$
after delay, by geometric growth of the volumes. No lower
bound on a conditional Pfaffian, nor a bound on
$\mathcal Z_m/\mathcal Z_0$, occurs. Section 3 controls the
vacuum. For normalized local observations the stronger result
in [Continuations](continuations.md) is needed.
