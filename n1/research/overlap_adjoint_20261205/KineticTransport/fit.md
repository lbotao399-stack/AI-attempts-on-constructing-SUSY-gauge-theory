# The same prescribed bare mass on every period with both kinetic readings fixed

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

## 1. Two inversions at the same physical scale

Use the hypotheses of [Start §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
including the pinned [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(blob **693327be07b624cd7c98344da10f6c6bab533fbb**).
On a fixed terminal plateau of that construction use its depth
$N$, spacing $a$, ratio $L$, transition index $u=\lceil N^\theta\rceil$,
$0<\theta<1$, and $\rho=L^{-\lceil\sqrt u\rceil}$. The **original**
fixed-ratio prescription has depth $n$, ratio $l$ and terminal
spacing $a_0^1$ as in [Transport §1](../../mass_gap_d01_vanishing_sea_mass_20261229/transport.md).
By [Common (4)](../overlap_schedule_common_dec26.md),
$a=a_0^1 l^{-n}$ and $n-kN$ is a fixed integer on this plateau,
where $L=l^k$. Retain the periodic gauge links, trivial imposed center,
all ranks, one adjoint Majorana with four antiperiodic seams, positive
Berezin exponent, Wilson weight and the same collar. Use the selected
equal periods $d$ of [Ward §6](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md).
Constants can depend on the fixed construction choices.

Take $0\le m\le a\rho$ in the **full** action $D_m=D+m(1-D)$.
We prove that the two kinetic readings of
[Spin §5](../../../milestones/overlap_spin_1_12.md) can be held
at their prescribed values exactly, with
$$
 \begin{split}
 \frac{G_{q_g}(-\log\langle\Psi_H,\mathcal H_0\rangle
                         -S_{\rm loop}-I_0)}
      {G_{q_g}(S_{\rm cl})}&=x_*,
       \qquad W^{\chi}_{q_f}=0,\\
 \left|\beta_{\rm bare}(m)-\beta_{\rm bare}(0)\right|
       +|z|+|\lambda|&\le C(1+n)^2(m/a)^2,\\
 \left|\mu_0(m)/a_0^1\right|&\le C(1+n)m/a .                         \tag{1}
 \end{split}
$$
The first reading is [Trajectory (2)](../overlap_occupied_trajectory_dec24.md)
on the integrated line, with its original fixed subtractions and
the normalized gauge Hessian at $2\pi e_0$ in physical units.
The second is the opposite-type two-leg reading of
[Hierarchy (1)](../overlap_antiperiodic_hierarchy_dec25.md)
at $\pm\pi(1,1,1,1)$, with the original projection on $T_0$.
The number $\lambda$ moves the auxiliary **massless** target to
$x_*+\lambda$, and $z$ adds to the last fitted wave in that
prescription only. The last reading is the signed mass in the
full local logarithm with the sixteen spin momenta of
[Common §3](../overlap_antiperiodic_common_dec25.md).
The separate original Ward quotient is treated in [Ward](ward.md).
It has a vanishing physical residual. Equality of that third
reading to zero at each positive mass is not asserted.

The parameter of [Refit (1)–(4)](../overlap_charged_refit_dec25.md)
is a dimensionless mass coordinate, denoted by $U$ here as in
[Ward §2](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) to distinguish it from the transition
index. At each $n,d$, take the unique small branch of Refit
$$
 \begin{gathered}
 \beta_{\rm bare}=\beta_n(\lambda(U))-2\kappa,\qquad
 m=U b_n(\lambda(U)),\\
 \lambda(0)=z(0)=0,\qquad
 |\lambda(U)|+|z(U)|\le C|U|^2.                                    \tag{2}
 \end{gathered}
$$
Here $\beta_n$ is the Wilson coefficient on the shifted massless
solution, $\kappa$ the fixed collar slope and $b_n$ the positive
mass unit of [Scalar (3)](../overlap_charged_scalar_dec25.md)
continued on the displacement disk. Refit includes all scalar
changes under the logarithm. Its two functions are even in
$U$ by charge modulo four, the triangular derivative has
$|1+\partial_z F_f|\le3/16$, and the branch has a uniform
complex disk. The AP specialization and its uniformity are
[Common §3](../overlap_antiperiodic_common_dec25.md).
In particular $b_n$ is evaluated on the shifted solution
**before** adding $z$. Keeping one $U$ for all $d$ would
in general give different bare masses.

## 2. Fixing the bare mass first

On a fixed complex displacement disk $|\lambda|<r$ about zero
inside the admissible interval of Trajectory, Refit §1 gives
$$
       0<|b_n(\lambda)|\le a_0^1 l^{-99n/100},\qquad
    \frac{a}{C(1+n)}\le b_n(0)\le\frac{Ca}{1+n}.                    \tag{3}
$$
The second pair follows from [Log (1)](../overlap_window_log_dec25.md)
on the charged eigenline, with $b_n(0)=a_0^1 l^{-4n}c_{n,0}$.
Only the unperturbed real point needs that estimate.

Take the analytic logarithm of $b_n(\lambda)/b_n(0)$ equal to
zero at the center. Its real part is bounded above by
$A_n=1+\log(C(1+n))+(n/100)\log l$, increasing $C$ to at
least one. For a value $w$ of this logarithm,
$|2A_n-w|^2-|w|^2=4A_n(A_n-\operatorname{Re} w)>0$.
Schwarz's lemma applied to $w/(2A_n-w)$ gives
$$
 \left|\log\frac{b_n(\lambda)}{b_n(0)}\right|
 \le\frac{2A_n|\lambda|}{r-|\lambda|}
 \le C(1+n)|\lambda|,\qquad |\lambda|\le r/2 .                       \tag{4}
$$
Thus only a linear price in the depth is needed even though
the available complex upper bound divided by the real unit
can grow exponentially.

Let $U_0=m/b_n(0)$, so $U_0\le C(1+n)\rho$. For $m>0$,
on $|U|\le4U_0$ the right hand side of (4) is bounded by
$C(1+n)U_0^2$ by (2), and tends to zero uniformly since
$(1+n)^3\rho^2\to0$. For large depth the analytic map
$$
                      U\longmapsto U_0\,\frac{b_n(0)}{b_n(\lambda(U))}
$$
has modulus at most $5U_0/4$ there and derivative of modulus
at most $5/8$ on $|U|\le2U_0$ by Cauchy's inequality. Its
unique fixed point in the latter disk is real positive.
There $|e^w-1|\le e^{|w|}|w|$ gives
$$
    |U-U_0|\le C(1+n)U_0^3,\qquad 0<U\le 2U_0 .                     \tag{5}
$$
At $m=0$ take the original solution. The same contraction
on the common disks with $U_0$ replaced in the radii by
$a\rho/b_n(0)$ gives analytic dependence on $m$ throughout
the smaller interval and across zero. In particular this
prescription uses no selection of different roots at the
two distances or on different words. Equations (2) and
(5), [Trajectory (6)](../overlap_occupied_trajectory_dec24.md)
and Refit (4) prove (1). The same interval remainder
of Trajectory (9) holds on the shifted unmarked history
since the fixed thresholds and $d_j$ are unchanged.
[Running (3)–(4)](../overlap_occupied_running_dec24.md)
therefore gives the same running coefficient. The mass
increment itself is carried by the marked arrays. No
mass-dependent change of the stationary increments or
of the gauge Hessian denominator was made.

For the sharp estimates take exactly $m=a\rho$, or one
common value in $[a\rho/2,a\rho]$ for all included periods.
All changes in the auxiliary coordinates in (1) tend to
zero faster than any fixed inverse power of $1+N$ on each
plateau. The original wave change $z$ acts by multiplication
on each centered degree as in Refit §1. It fixes the empty
word and has no effect on a physical insertion formed
before that transfer. The increasing schedule has its own
wave fits. Its gauge input must still be moved to the actual
$\beta_{\rm bare}(m)$ of (2). This step and the normalization
are proved in [Division](division.md).
