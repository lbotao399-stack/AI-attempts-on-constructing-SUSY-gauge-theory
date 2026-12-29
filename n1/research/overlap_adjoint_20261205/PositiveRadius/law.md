# The original auxiliary steps on the refitted positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

## 1. Parameters and fields

Assume the inputs of [Fit §§1–2](../KineticTransport/fit.md),
[AP Target §1](../overlap_ap_target_dec25.md) and
[Start §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md), including the November
[local integration](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
at the sections specified there. Here the **original** auxiliary
steps have ratio $l$, depth $n$, spacing $a_j=a_0^1 l^{-j}$
and $V_j=(d/a_j)^4$ sites at level $j$, on a selected equal
period $d$. Thus $a=a_n$. Use the four antiperiodic seams,
periodic gauge, full compact gauge action, one adjoint Majorana
field with positive Berezin exponent and no center twist.
On a fixed terminal plateau with increasing prescription depth
$N$ and ratio $L=l^k$, the integer $n-kN$ is fixed. The
increasing prescription specifies
$$
 u=\lceil N^\theta\rceil,\qquad 0<\theta<1,\qquad
 \rho=L^{-\lceil\sqrt u\rceil},\qquad
 m=a\rho,\qquad D_m=D+m(1-D).                                      \tag{1}
$$
Use exactly the bare inverse gauge coupling of Fit (1)–(2).
The same proof of the estimates below applies also at the
undisplaced inverse coupling of #1611. Use a single choice
in any experiment. The bare end is common to both auxiliary
calculations by [Division (1)](../KineticTransport/division.md).
Their gauge draws and retained rows are distinct. The noisy
ternary measurements are the original physical ones.

Let $y=x_n$ be the original weak-coupling comparison number
of [Trajectory](../overlap_occupied_trajectory_dec24.md).
It is between fixed positive multiples of $1+N$ on this
plateau. Use
$$
 t=\left\lfloor\frac{\log_l\log y}{8}\right\rfloor,\qquad
 V_t\le (d/a_0^1)^4\sqrt{\log y}.
$$
As in Start, $P_N$ denotes a polynomial bound, enlarged
finitely many times. Its constants may depend on the fixed
construction and plateau. All large-depth inequalities
are imposed at **each fixed period** first. At a diagonal
stage take the largest onset for the finitely many periods
and test classes then required. In particular for any
fixed $C,c>0$ on the plateau
$$
 y^C\rho^c\longrightarrow0,\qquad
 \frac{\log(1/\rho)}{\log(1/a)}\longrightarrow0,\qquad
 \frac{\log(1/\rho)}{N^{\theta/2}}\longrightarrow\log L .          \tag{2}
$$
No positive lower bound on $\theta$ across plateaus is used.

Take $d\mu$ and brackets $[\,\cdot\,]_m$ as in Start §3,
with the original auxiliary history and the chosen gauge
coupling. Thus brackets divide by the full physical
$\mathcal Z_m=\int p_m\,d\mu$ without putting the Pfaffian
$p_m$ in $d\mu$. Use [Source (1)–(6)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
for the unscaled centered coefficient ket $T^m_{I,j}$ on
the full $12V_j$ output slots after the list $I$.
The output map is $B_j$ of
[Moving §1](../overlap_division_moving_dec24.md).
As in Division §1 take the extra final wave $z$ of Fit
only in the original kinetic readings. If applied to
the terminal output its scale per slot is $e^{z/2}$
in the wave convention, or its inverse for the reverse
change. Either costs at most $e^{|z|/2}$, and it fixes
the empty word. The observation steps above level zero
are unaffected.

In particular for a chiral list, with $P_{m,j}(A)$
the positive complete-line read of Source §3 compulsory
on $A$ and summed on output lines, use
$$
 \|T^m_{I,j}\|
    \le\sum_{\substack{A\subseteq I\\\mathrm{assignments}}}
              \sqrt{P_{m,j}(A)P_{m,j}(I\setminus A)},\qquad
 d\nu_m=P_{m,t}(\varnothing)\,d\mu/\mathcal Z_m.                    \tag{3}
$$
The norm is the exterior Hilbert norm. The inequality
works also for rows depending on this same draw.
The linear reading on the empty list uses
$\|\xi_t\|=2^{3V_t}$. In particular $\nu_m$ dominates
the variation of the unmarked output. The genuine
physical centered ket multiplies each original slot
and each output slot by $\sqrt{1-m}$ before restoring
the prescribed incidences. These factors are contractions
on the real sequence.

## 2. Small mass activity with its actual scale

In the original prescription use the displaced massless
solution at target $x_*+\lambda$ as the reference.
The shift, last wave and original mass coordinate
$U=m/b_n(\lambda)$ satisfy
$$
                 |\lambda|+|z|\le C(1+n)^2\rho^2,\qquad
                         |U|\le C(1+n)\rho
$$
by Fit (1)–(5). All predicates are the original fixed
real ones. Insert the full mass on the raw list as in
[Ball §1](../overlap_charged_ball_dec25.md). It is the
product of the signed complete-line factors of Source §1
at every site, with **no** source counterterm in the action.

At level $j$ the single mass array in Ball (1), at the
constant test, has per-anchor cost at most
$$
 C |U|\,a_j^4\|C_{j,0}(\lambda)\|\le C|U|\,a_j/(1+j).              \tag{4}
$$
The fixed factors $h^2(a_0^1)^{-3}$ and the bound in
[Tests (5)](../overlap_division_tests_dec24.md) are
included in $C$. Use the signed charged eigenline of
[Scalar §1](../overlap_charged_scalar_dec25.md).
At zero displacement (4) is [Log (1)–(2)](../overlap_window_log_dec25.md),
on the history from $n$. To check the displaced bound,
on this eigenline replace $n$ by $j$ in the logarithm
argument of Fit (3)–(4). The nonzero factors and the
uniform complex bound $l^{(3+1/100)j}$ on their inverse
product hold also at an intermediate level by
[Continuation §1](../overlap_division_continuation_dec25.md).
Thus the logarithm of the ratio costs at most
$C(1+j)|\lambda|$ on the real shift. The signed eigenline
is all that occurs. Alternatively the other eigenline
has the same bound by the two-sided estimate of
[Transport (4)](../overlap_charged_transport_dec25.md)
at zero and the identical nonzero-factor argument.

At radius $2|U|$ in the mass coordinate bound (4) by
$h_j=P_N^0\rho a_j$ with one fixed polynomial $P_N^0$.
The symbol $h_j$ here is the allowance of
[Analytic §2](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md), distinct from the fixed
slot weight $h$. Let $p\ge1$ be a polynomial bound
on the one-step nonlinear prices in
[Connected (2)–(3)](../overlap_division_connected_dec24.md).
Let $G_j$ be the per-anchor mass cost at degrees at
least two, counting a new numerical extraction just
once. As in Analytic (1)–(3), now with fixed ratio $l$,
$$
 \begin{aligned}
 G_n&=0,\qquad
 G_j\le C l G_{j+1}+2p(h_{j+1}+G_{j+1})^2,\\
 G_j&\le16p h_j^2,\qquad H_j\le P_N\rho a_j .                       \tag{5}
 \end{aligned}
$$
Here $H_j$ is the total nonempty mass increment cost.
Indeed choose $C/l\le1/2$ in the original large-ratio
choices. After $16p h_0\le1/2$ the two contributions
are at most $8p h_j^2$ and $8p h_j^2/l^2$. A one-step
conversion to a hit costs another fixed polynomial.
The scalar at first order vanishes by charge modulo four.
The sum over sites for the uniform mass is included in
the anchored operation. The raw start, label allocation,
exponential divisors and saturation of repeated coordinates
are exactly those of Analytic §1. No polynomial in $N$
is accrued separately at each step of the linear transport.

## 3. All stops and the measured birth

Use $u_j$ for the displaced unmarked exponent and
$b_N(j)$ for the numerical **pure mass** exponent
extracted through level $j$, with $b_N(n)=0$. This is
a pressure exponent, distinct from the mass unit $b_n(\lambda)$.
This bookkeeping agrees with the all-stop calculation
of [the parallel audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c35330d5826ba3431cfd8e76e674a45cefffd52d/n1/research/d01_1611_common_trajectory_audit_dec29/U13-actual-positive-all-stop-pressure.md).
By (5) at each stop
$$
 \begin{aligned}
 |b_N(0)-b_N(j)|
 &\le P_N\rho^2
       \sum_{\substack{0\le i<j\\\mathrm{original\ levels}}}V_i a_i^2
 \le \frac{P_N\rho^2}{l^2-1} V_j a_j^2 .                            \tag{6}
 \end{aligned}
$$
The upper bound on the displacement disk at level zero
is $e^{C V_0}$ after both extractions, by Ball (4) and
[Division §2](../KineticTransport/division.md).
The reference lower bound at $(0,0)$ is $e^{-w_0 V_0}$.
By the Cauchy estimate there, after the period onset
$$
 |e^{-u_0-b_N(0)}\mathcal Z_m|\ge e^{-w_0 V_0}/2 .
$$
In all exponentials at real data one may equivalently
take real parts for modulus estimates. Restoring just
the steps below $j$ and using [AP Radius (2)](../overlap_ap_radius_dec25.md)
gives
$$
 -\frac1{V_j}\log|e^{-u_j-b_N(j)}\mathcal Z_m|
 \le (w_0+\log 2)l^{-4j}
  +\frac{C_{l,h}(1+\log x_j)+P_N\rho^2a_j^2}{l^4-1}.               \tag{7}
$$
The factors are taken on the same branch in every
numerator. No bound on $\mathcal Z_m/\mathcal Z_0$
without extraction is used.

At $t$, after the two extractions the absolute sum
over all remaining unmarked and pure mass terms costs
at most $\exp(C(1+x_t)V_t+C V_t H_t)$ by
[Retained §3](../overlap_division_retained_dec24.md).
Use the **linear** row in (3) after pushing the
coefficient measure to $t$, and (7). This gives
$$
       \int d\nu_m\le K_t',\qquad
       K_t'=\exp(C(1+x_t+w_0)V_t).                                 \tag{8}
$$
The constant in $K_t'$ can be increased finitely many
times. For each fixed period, $\log K_t'/\log y\to0$.
In particular all later uses of $K_t'$ to a fixed power
are allowed after the period delay. This argument does
not take absolute values over the unintegrated fine
histories before the positive reading.
