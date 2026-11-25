# Integrated regulator error for the transverse Wilson ghost bubble

Fix a simple gauge group and any adjoint basis color $b$. Use the October
external momentum $t e_0$, both marks $(\operatorname{coord}1,b)$, and
loop momentum $k\in\mathbb R^4$. With the original Wilson symbol
$s(k)=\sum_{j=0}^3(2-2\cos k_j)$, the bare massless lattice ghost bubble is

$$
\frac{4G.\mathrm{casimir}\,\sin^2(k_1)}{s(k)s(k+te_0)}.
$$

Let $E_{b,\mu}(k)$ be the raw second $t$ derivative at $0$ of the
regulated source color trace $\operatorname{tr}(\mathrm{lowerJet})$ minus
this expression. The regulated ghost film is $\mathrm{coring}(G,\mu)$.
The checked `bare_ghost_annulus` gives
$|E_{b,\mu}(k)|\le C_G\mu^{20}/|k|^{24}$ on
$0<\mu\le |k|\le1$, uniformly in $b$.

For $0<\mu\le r\le R\le1$, the original shell is
$\mathrm{orbShell}(r)\setminus\mathrm{orbShell}(R)=\{r<|k|\le R\}$.
Its four-dimensional Lebesgue integral satisfies

$$
\begin{aligned}
\int_{r<|k|\le R}|E_{b,\mu}(k)|\,d^4k
&\le 2\pi^2 C_G\mu^{20}\int_r^R u^{3-24}\,du\\
&=\frac{C_G\pi^2\mu^{20}}{10}(r^{-20}-R^{-20}).
\end{aligned}
$$

To check integrability, use the exact regulated color trace. Its
momentum dependence is rational in $s(k),\,s(k+te_0)$, with real
trigonometric numerators. At $t=0$ on the shell, $s(k)\ge|k|^2/16>0$,
$s(k)+\mu^2>0$ and
$s(k)+\mu^{20}(s(k)+\mu^2)^{-9}>0$. The rational function is jointly
smooth near $(0,k)$. The second external derivative is continuous in $k$
on the shell. The radial integrable envelope then gives absolute integrability.

The source momentum measure multiplies $d^4k$ by $(2\pi)^{-4}$.
The positive ghost-bubble weight in `Rally.coin` and `rod_plucked` is
$1/2$. For this contribution to the kinetic tally the bound therefore becomes

$$
\frac{C_G\mu^{20}}{320\pi^2}(r^{-20}-R^{-20}).
$$

The finite-color trace and direction marks are those of
`OctoberBareGhostBubble.lean`. The angular normalization is
`YM.Stationary.shell_turn`, the measure is `YM.Stationary.cartWeight`,
and the external derivative is `YM.Stationary.flareY 2`.
