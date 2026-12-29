# Real target sensitivity of the short gauge averages

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

Use [Fit](fit.md) and [Division](division.md). The selected
$m=a\rho$ moves the massless reference by at most
$C(1+n)^2\rho^2$. A short gauge average can have a support
cost as large as $\exp(Cy/\sqrt{\log y})$ in the available
bound, with $y=x_N$ growing linearly in $N$ on the plateau.
Multiplication by $\rho^2$ alone gives no useful estimate
with that cost.

## 1. Elementary analytic estimate

Let $f$ be a scalar analytic on a neighborhood of
$|\lambda|\le r$, of modulus at most $H\ge1$ there and
at most $M\ge1$ for real $|\lambda|\le r/2$.
For an integer $p\ge1$ satisfying $H2^{-p}\le1$,
$$
   \sup_{\substack{\lambda\ \mathrm{real}\\|\lambda|\le r/2}}
     |f'(\lambda)|
       \le\frac{4(M+1)}{r}
            \sum_{\substack{1\le j\le p\\\mathrm{cosine\ modes}}} j^2
             +\frac{2(p+2)}{r}.                                    \tag{1}
$$
In fact on this real interval the degree-$p$ Taylor
polynomial has norm at most $M+1$ by Cauchy's coefficient
bound. The differentiated tail costs at most
$$
     \frac{H}{r}\sum_{\substack{j>p\\\mathrm{Taylor\ orders}}}
            j2^{1-j}=\frac{2H}{r}(p+2)2^{-p}.
$$
Write the polynomial at $\lambda=(r/2)\cos t$ as a cosine
polynomial using $2\cos t=e^{it}+e^{-it}$. Each nonconstant
coefficient has modulus at most $2(M+1)$ by integration
against $\cos(jt)$ on $[0,\pi]$. For $0<t<\pi$,
$|\sin(jt)/\sin t|\le j$ by summing $j$ unit phases.
Differentiate and extend to the endpoints by continuity.
This proves (1), also for complex-valued functions.

## 2. A disk for one short average

Use the gauge averages $Y$ of
[Widths (1)](../overlap_division_widths_dec25.md), with
$h<h_*=\lceil y(\log y)^{3/2}\rceil$ in fine units.
This class has the stated six derivatives, bounded site
factors and bounded total weight. For this subsection use
the **original** fixed ratio $l$, since the bare law is
identical by [Division (1)](division.md). At the common
spacing $a$ the two terminal values of the running argument
differ by a fixed constant,
$$
 x_n^1-x_N^2=x^1-x^2+\frac{11}{3\pi^2}\log(a_0^1/a_0^2)
$$
by [Common §3](../overlap_schedule_common_dec26.md).
Thus a fixed multiple of the original short threshold suffices.
The proof of Widths §2 keeps that multiple in its constants.
Hold the tested function and profile fixed as the bare
coupling varies. Write $f(\lambda)=\mathbb E_{0,\lambda}Y$
for the corresponding normalized massless scalar, using the
original shifted gauge law.

On a fixed smaller disk of [Division (2)](division.md)
this function is holomorphic and
$$
                 |f(\lambda)|\le \exp(C_d(1+n)).                  \tag{2}
$$
Here are the bounds needed on its numerator. Use one commuting
square-zero label before the first step. Removing the value
at identity from this insertion leaves that numerical part
bounded by $C_B$ on its compact support $B$. By Widths §2
the remaining regular and assigned terms cost at most
$C P_n' a^4$ per anchor at unit radius, where
$$
 P_n'=C(1+x_n^1)^C
       \exp\!\left(C\left(1+\frac{h_*}{\lceil(\log x_n^1)^2\rceil}
                    \right)\right).
$$
The derivative bound, connected cover of the actual runs,
and attachment to a supplying flag there are independent of
the trial displacement. For complex couplings use
[Continuation §1, items 1–3](../overlap_division_continuation_dec25.md).
The absolute Gaussian cost on a cover of size $q$ is at
most $\exp(C_l q/(1+\log x_j^1)^{52})$ at a step of fixed
ratio. The spare exponential covers it, retaining the
same linear constant after the original delay. The domains,
masks, unmarked tests and held arguments stay real and fixed.
This uses only the marked local integration before any
positive squared estimate.

At the single degree the linear estimate of
[Gauge (2)](../overlap_division_gauge_dec24.md) without
a change of radius costs at most $C l$ per step, including
each newly removed scalar. One may take $C l\le l^{6/5}$
by the ratio choice. Hence the nonscalar remainder at the
bottom costs at most $C P_n'a^4 l^{6n/5}$ per anchor.
The scalar sum, using all roots at each output level $j$,
costs at most
$$
     C_d P_n'\sum_{\substack{0\le j<n\\\mathrm{levels}}}
                  (a l^{n-j})^{-4} a^4 l^{6(n-j)/5}
                  \le \frac{C_d P_n'}{l^{14/5}-1}.
$$
There is only one distinguished label, so the removed
scalar enters linearly. The bounded bottom evaluation and
division of Division §2 now prove (2) since
$\log P_n'/(1+n)\to0$. All large constants in (2) are
independent of the particular average in this class.

For real $\lambda$ positivity of the original massless
gauge marginal gives $|f|\le C_B$. Apply (1) with
$p=\lceil(1+C_d)(1+n)/\log 2\rceil$ after making $C_d$
positive. We obtain, on a fixed smaller real interval,
$$
     |\mathbb E_{0,\lambda}Y-\mathbb E_{0,0}Y|
                       \le C_{d,B}(1+n)^3|\lambda| .               \tag{3}
$$
The bound is uniform over the tested averages. In particular
for the actual displacement of Fit and the true massive law,
[Local (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/local.md) at that displacement gives
$$
     |\mathbb E_{m,\lambda}Y-\mathbb E_{0,0}Y|
          \le C_{s,d,B}\left(a^{4/5}+(1+n)^5\rho^2\right).           \tag{4}
$$
The use of Local (5) requires the fixed-stop bound of
Division (2) and the shifted array bounds of Division §3,
with its positive evaluation only at real parameters.
Widths $h\ge h_*$ are handled directly by the long-link
comparison in [Selection](selection.md). The bounded Borel
polar stencils of the local elementary columns use
[Table §4](../overlap_joint_schedule_table_dec26.md) separately.
In particular (2) does not apply a derivative to a polar
frame at a singular clover.
