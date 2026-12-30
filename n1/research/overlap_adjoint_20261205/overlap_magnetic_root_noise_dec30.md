# The root-gradient cost of the magnetic pair and a finite link correction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2d385d748e198a5185106a8f8ba2905b2cb6c203).
[Lean proof and replay](MagneticRootNoise/README.md).

I test the sufficient bound [Turns (6)](overlap_magnetic_turns_dec30.md)
against the unit-covariance square [Square (6)](overlap_window_square_dec29.md).
The comparison in §3 is conditional on matching those two calculations.
The finite Poisson calculation and its local error bound require no
interacting estimates.

## 1. The root left by the copied column

Use the flat tree slice of [Elimination (2)–(3)](overlap_window_step_dec25.md)
at $s+1\to s$ with output tangent zero. Write $D$ for the fine curl,
$M$ for its metric, $Q$ for the rooted **predictor** $Q_r$, $\alpha>0$
for the noise stiffness and $C$ for the unit covariance. Thus
$$
 H=D^\dagger M D+\alpha Q^\dagger Q,\qquad C H=1,\qquad C\ge0 .
$$
The physical covariance is $C/\beta_{s+1}$. Indeed the single-link
price $1-\operatorname{Tr}U/2$ has second derivative
$-\operatorname{Tr}(X^2)/2$ along $\exp(tX)$.
Use [Stationary §§1–2](overlap_occupied_stationary_dec24.md),
[Gauge §§1,3](overlap_window_gauge_dec25.md) and their
[November §§7.1, 7.3, Theorem 8.1 and (8.37)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
hypotheses. In particular the color basis is the original skew Pauli
basis with metric $-\operatorname{Tr}(XY)/2$.

On the auxiliary periodic coarse grid of side $n$, write
$\bar g=n^{-4}\sum_{\substack{z\\\mathrm{sites}}}g(z)$.
Let $E(g)$ take a constant color vector to that vector times
$g(z)-g(z+\hat\mu)$ on each positive bond $(z,\mu)$. Write $R(g)$
for the fine negative gradient of the extension of $g-\bar g$
constant on each rooted tree. It vanishes on tree bonds. The
rooted gradient identity of Elimination §1 gives
$$
 DR(g)=0,\qquad QR(g)=E(g),\qquad
 C Q^\dagger E(g)=\alpha^{-1}R(g).                               \tag{1}
$$
The last identity follows by applying $C$ to $H R(g)$.

Fix one sampled chain from a root $x$, one incoming color $j$
and one diagonal spin entry of the Weyl block. Let $T$ be the
three real output colors of the open response minus the derivative
of the original sampled adjoint, in site-mean units as in Square §3.
On a complex block take the real diagonal spin components and retain
the other squares in the remainder. Write $A$ for the map
$X\mapsto[X,\mathrm i\sigma_j]$ in the supplied color basis. Then
$$
 T R(g)=(g(x)-\bar g) A,\qquad
 \operatorname{Tr}(A A^\dagger)=2^2+2^2=8 .                       \tag{2}
$$
In fact the stationary lift of a pure gradient is the pure gradient
of the extension on the next tree. It realizes zero curl and zero
bond mismatch and the slice Hessian is invertible. Each tree has the
same cardinality, so this extension preserves the mean. Along a signed
fine path from $Ly$ to $z$ the sum of $-d v$ is $v(Ly)-v(z)$.
The adjoint copy contributes the negative of that sum. By
[Rotation (1)–(2)](overlap_window_rotation_dec29.md) the bare open
response contributes $v$ at the final child. Subtracting every
copy leaves $g(x)-\bar g$. This is valid for each offset and path
order in [RootResponse](MagneticRootNoise/RootResponse.lean).

For the cover reading take the limiting open symbol off zero.
It can be sampled on auxiliary periodic cell meshes, omitting the
whole zero cell frequency. A centered root function has no zero
cell frequency, including after the repeated tree extensions.
The omitted fiber therefore does not affect (2). At fixed finite
history the square of the limiting symbol with the gapped conditional
covariance is bounded by a history-dependent constant times
$1+|p|^{-2}$ near cell momentum $p=0$. This uses the shifted-pole
and bounded-lift estimates of Square §3. The nonzero discrete shells
of radius $2^{-j}r$ have at most $C(n2^{-j}r)^4$ points and are
empty below the mesh. Thus the normalized contribution of
$0<|p|\le r\le1$ is bounded by $C' r^2$ uniformly in $n$.
Off that ball use Riemann convergence. This is an auxiliary
quadrature after the open limit. No physical antiperiodic zero
momentum column is assumed.

## 2. Exact variance decomposition

Write $\Delta$ for the positive nearest-neighbor Laplacian on this
grid and $\nabla$ for its forward differences, using counting norms.
The centered solution $f$ of $\Delta f=\delta_x-n^{-4}$ is unique.
Indeed adding the map $g\mapsto\sum_{\substack{z\\\mathrm{sites}}}g(z)$
as a constant function gives the quadratic form
$\|\nabla g\|^2+(\sum_{\substack{z\\\mathrm{sites}}}g(z))^2$.
Its kernel is zero by connectivity. Testing against the constant
one gives $\bar f=0$. Hence
$$
 \langle\nabla f,\nabla g\rangle=g(x)-\bar g,\qquad
 \|\nabla f\|^2=f(x).
$$
For $T_g=T-A E(g)^\dagger Q$ use the ordinary trace on the three
output colors. Equations (1)–(2) give
$$
\begin{aligned}
 T C Q^\dagger E(g) A^\dagger
   &=\frac{g(x)-\bar g}{\alpha} A A^\dagger,\\
 A E(g)^\dagger Q C Q^\dagger E(g) A^\dagger
   &=\frac{\|\nabla g\|^2}{\alpha} A A^\dagger,\\
 \operatorname{Tr}(T C T^\dagger)-\operatorname{Tr}(T_g C T_g^\dagger)
   &=\frac8\alpha\left(2(g(x)-\bar g)-\|\nabla g\|^2\right)\\
   &=\frac8\alpha\left(f(x)-\|\nabla(f-g)\|^2\right).
\end{aligned}                                                       \tag{3}
$$
In particular $T_f R(g)=0$ for every $g$. For $n>1$ the centered
point has squared edge norm eight, including the two orientations
represented by distinct positive bonds at $n=2$. Test (3) with
$g=(1-n^{-4})(\delta_x-n^{-4})/8$. Positivity gives
$$
 \operatorname{Tr}(T C T^\dagger)
  \ge \frac{8 f(x)}{\alpha}\ge\frac{(1-n^{-4})^2}{\alpha}.
$$
Each of the six input spin and color columns has this bound before
the trace divisor six. The omitted output squares are nonnegative.
Average over sites and the sampled chains with total weight one,
then take the auxiliary period limit. For the original rows
$\delta_s=0$ in Square (3), giving
$$
                       u_s-2 b_{X,s}\ge 1/\alpha .                 \tag{4}
$$
The formal hypothesis `rootCover` records this identification by a
limit of nonnegative averages of upper bounds on the finite variances.
The [finite proofs](MagneticRootNoise/RootVariance.lean) use (1)–(2)
as matrix and path hypotheses. The analytic identification of the
cover symbols with a physical running history is separate.

## 3. Obstruction for the original rate

Keep the fixed ratio $L$ of [Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md).
In integration order $0\le i<N$ put $s=N-1-i$ and use the incoming
$\beta_{s+1}>0$, $y_i=\alpha\beta_{s+1}$, as in
[Vacuum after (10)](overlap_order_vacuum_dec26.md). The wave and scalar
eigenvalue in this order are $z_i$ and $\lambda_i$ of Turns.
The quantitative matching hypothesis of `Schedule.rootFit` is
$$
 \sum_{\substack{0\le i<N\\\mathrm{integration\ steps}}}
    \frac{u_s-2b_{X,s}}{\beta_{s+1}}
 \le B+\sum_{\substack{0\le i<N\\\mathrm{integration\ steps}}}
       (z_i+\log\lambda_i).                                       \tag{5}
$$
For example, [Wave (1)](overlap_deletion_wave_dec28.md) gives
$z_i=-2b_{X,s}/\beta_{s+1}+w_s^{\rm pole}-w_{s+1}^{\rm pole}+2\rho_s$.
The endpoint difference and the sum of absolute remainders must be
uniformly bounded. The mass comparison requires the product of **the
same** $\lambda_i$ as in Pair (2). In the fixed-ratio calculation
[Witness (4), (13)](overlap_running_witness_dec25.md) the local terms
$P^{\rm loc}_{s+1}-P^{\rm loc}_s$ telescope. The remaining error is
bounded by the endpoint comparison and the converging sum of
$C x_{s+1}^{-5/4}$. [Mass units (2)](overlap_window_mass_unit_dec29.md)
controls a product norm on the increasing schedule. Its hypotheses
and the Wave hypotheses on A do not by themselves prove (5) on P.

From Turns (7), with $\eta_0=\eta_{N-1}=1$, each interior $i$ costs
at most $(\log 2)/(9y_{i-1})$ in $-\log\eta_i$. These preceding
indices form a subset without repetition. By (4)–(5), if also
$y_i\le A(N-i)$ for a constant $A>0$, then
$$
\begin{aligned}
 \sum_{\substack{0\le i<N\\\mathrm{integration\ steps}}}
  (z_i+\log\lambda_i+\log\eta_i)
 &\ge (1-\log 2/9)
       \sum_{\substack{0\le i<N\\\mathrm{integration\ steps}}} y_i^{-1}-B\\
 &\ge \frac{1-\log 2/9}{A}\log(N+1)-B .
\end{aligned}                                                      \tag{6}
$$
Here $A$ denotes the strength bound. A uniform upper bound $K$ in
Turns (6) therefore forces
$$
 N+1\le \exp\!\left(\frac{A(K+B)}{1-\log 2/9}\right).
$$
See [RootCeiling](MagneticRootNoise/RootCeiling.lean). This excludes
this sufficient rate on histories satisfying the displayed hypotheses.
The true loss in [Loss (6)](overlap_magnetic_loss_dec29.md) can be
larger than the guaranteed loss of Turns. There is no upper bound
on the true loss in (6).

## 4. Finite range in the original link coordinates

Start with the identity filter $F_0$ and $g_0=0$. For integer $k\ge0$
put $R=2^k$ at step $k$ and take
$$
 F_{k+1}=F_k-\frac{R^2}{16}\Delta F_k^2,\qquad
 g_{k+1}=g_k+\frac{R^2}{16}F_k^2\delta_x .
$$
Here the square is composition. Thus $\delta_x-\Delta g_k=F_k\delta_x$.
The filter has range at most $R-1$ by
$2(R-1)+1=2R-1$. For $k>0$ the potential has range at most $R-2$.
Both endpoints of every link where $E(g_k)$ is nonzero admit paths
to $x$ of length strictly less than $R$. This statement holds across
wraps without a divisibility condition on $n$.

On a Fourier mode of Laplacian eigenvalue $0\le t\le16$ the
multiplier $h_k$ of $F_k$ satisfies
$$
 h_0=1,\qquad h_{k+1}=h_k(1-R^2 t h_k/16).
$$
The number $R^2t h_k/16$ is sent to four times itself times its
complement. Since $4v(1-v)=1-(2v-1)^2$ for $v\in[0,1]$,
$$
 0\le h_k\le1,\qquad R^2 t h_k\le16 .
$$
Use the native [character transform](../mass_gap_native_free_gradient_20261228/NativeFourierParseval947.lean)
with counting measure and no factor in the forward transform.
For frequency $\ell$ write $t_\ell$ for its eigenvalue and $r_\ell$
for the maximum absolute centered integer coordinate. By
[RootModes](MagneticRootNoise/RootModes.lean) and
[RootFilter](MagneticRootNoise/RootFilter.lean),
$$
 \|\nabla(f-g_k)\|^2 =
 n^{-4}\sum_{\substack{\ell\ne0\\\mathrm{periodic\ frequencies}}}
            h_k(t_\ell)^2/t_\ell .                                \tag{7}
$$
At zero the energy vanishes even though $g_k$ can have nonzero mean.
Use [the inverse-symbol estimate](../mass_gap_native_sup_pair_20261228/ActualNativeInverseSum.lean)
$16r_\ell^2\le n^2t_\ell$. At $r_\ell\le n/R$ use
[the inner shell sum](MagneticSource/LocalShell.lean) for $r_\ell^{-2}$.
At $r_\ell>n/R$ use $h_k(t_\ell)\le16/(R^2t_\ell)$.
The shell at integer radius $m\ge1$ has at most $80m^3$ points and
$$
 \frac{80}{m^3}\le \frac{160}{m^2}-\frac{160}{(m+1)^2}.
$$
Thus the outer sum of $r_\ell^{-6}$ is at most $160(R/n)^2$ even
for $R>n$. The two contributions to (7) are bounded by
$$
 \frac{n^2}{16 n^4}80(n/R)^2+
 \frac{16^2}{n^4 R^4}\left(\frac{n^2}{16}\right)^3
                 160(R/n)^2=\frac{15}{R^2}.
$$
By (3) the variance above the exact optimum at physical covariance is
$$
 0\le
 \frac{\operatorname{Tr}(T_{g_k}CT_{g_k}^\dagger)
      -\operatorname{Tr}(T_f CT_f^\dagger)}{\beta_{s+1}}
   =\frac{8\|\nabla(f-g_k)\|^2}{y_i}
   \le\frac{120}{y_i R^2}.                                        \tag{8}
$$
See [RootShell](MagneticRootNoise/RootShell.lean) and
[RootLocal](MagneticRootNoise/RootLocal.lean).

## 5. Summation and scope

Assume the lower bound $y_i\ge A(N-i)$ with $A>0$ in this paragraph.
For $s=N-1-i$ choose $R$ a power of two such that
$$
 (1+\log(s+1))^{3/2}\le R^2\le 4(1+\log(s+1))^{3/2}.
$$
For $u=\sqrt{1+\log(s+1)}$ and $v=\sqrt{1+\log(s+2)}$ use
$u\le v\le2u$ and $1/(s+1)\le2(v^2-u^2)$, by
$\log w\le w-1$ applied to both reciprocal ratios. Thus
$$
 \frac1{(s+1)u^3}\le\frac{2(v-u)(v+u)}{u^3}
       \le 12\left(\frac1u-\frac1v\right).
$$
The sum of (8) over the history is at most $1440/A$, also for
probability averages and their limits on changing auxiliary grids.
The choice is independent of those grids and of the depth.
See [RootCalendar](MagneticRootNoise/RootCalendar.lean).

In (8) the subtracted linear term uses the closed noise mismatch
at fixed zero output and the rooted predictor. The straight path $Q$
of Rotation §1 can differ from this predictor on transverse fields.
The optimum here is over the corrections $A E(g)^\dagger Q$ in (3).
The remaining variance $\operatorname{Tr}(T_f C T_f^\dagger)$,
the other spin entries, and propagation of changed rows are unpaid.
[Integrand §1](overlap_occupied_integrand_dec24.md) uses clipping
in the raw fine tree gauge. Its identity-chart agreement does not
establish `Draw.raw` on all links. The caps on the integrated
unmarked and marked histories, physical A/P identification and
the sector inputs to [U1](../mass_gap_formal_20261227/COMPLETION.md)
remain necessary. No grade change or independent review is claimed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
