# Bulk coefficient and positive low-mode remainder of the physical mass response

Issue #305, adjoint overlap C14/C18. Main input `dc54a6364401c8562a839fb2bea20753bf1f3d07`. Li Botao, operator. OpenAI Codex, calculation. Use the same $N=32b$, $V=N^4$, and running bare coupling $\beta=4\log N/K_0$. For $0\le m\le1$ the full massive vacuum integral is $Z_m$, with overlap $D_m=m+(1-m)D$ in the original orientation. All mass comparisons below are at the same bare coupling. The reference [positive-mass comparison of PR #331](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb897e4bb0d471a83f3d8569bef076dc18053c2b/n1/research/overlap_adjoint_20261205/massive_hard_trace_extraction.md) uses a fixed hard spectral band and approximates the associated local insertions. Here the fluctuating gauge law also determines the limiting bulk coefficient with a cutoff tending to zero in lattice units.

## Normalized derivative

Write $x=m^2$ and let $\sigma_i$ be the singular values of the **massless** $D$ at the original gauge field, including all multiplicities. Normality and $\operatorname{Re}D=D^*D$ give
$$
 \operatorname{Pf}(CD_{\sqrt{x}})
 =\prod_{i\ {\rm fine\ modes}}\big[x+(1-x)\sigma_i^2\big]^{1/4}.
$$
This is the positive Pfaffian for $x>0$ and its continuous massless value at zero. In particular $p\le\operatorname{Pf}(CD_{\sqrt{x}})\le1$ for $0\le x\le1$. The vacuum lower bound and the pure gauge upper bound in [the running pressure proof](running_massless_pressure.md) thus hold for every $Z_{\sqrt{x}}$ with the same constants. The upper Chernoff estimate for $E=S_W/4$ and the mean estimate for every $m$ follow by the same ratio $\widehat Z_m(\beta/2)/\widehat Z_m(\beta)$, where the hat removes the common $e^{6\beta V}$. Consequently [the sorted spectral comparison (2) and counting bound (3)](running_overlap_spectral_density.md) hold under every such massive gauge law with constants uniform in $m$. These estimates use the unchanged massless singular values as observables. [Source spectral mass formula](spectral_mass.md).

At $x>0$ differentiate the positive compact integral. With $\langle\cdot\rangle_{\sqrt{x}}$ denoting normalization by $Z_{\sqrt{x}}$ at this $\beta$,
$$
 \partial_x\log Z_{\sqrt{x}}=
 \frac14\left\langle\sum_{i\ {\rm fine\ modes}}
 \frac{1-\sigma_i^2}{x+(1-x)\sigma_i^2}\right\rangle_{\sqrt{x}} .    \tag{1}
$$
For a fixed physical upper mass $M>0$, take $0\le x_1<x_2\le M^2/N^2$. Set $\eta=\beta^{-1/18}$. The exact decomposition into a computed term and a positive remainder is
$$
\begin{aligned}
 \log\frac{Z_{\sqrt{x_2}}}{Z_{\sqrt{x_1}}}
 &=3V(x_2-x_1)
  \left[\frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}
              \frac{1-A(k)}{A(k)}\,d^4k+e_N(x_1,x_2)\right]\\
 &\quad+\frac14\int_{x_1}^{x_2}
 \left\langle
  \sum_{\substack{i\ {\rm fine\ modes}\\\sigma_i<\eta}}
 \frac{\eta^2-\sigma_i^2}
 {[x+(1-x)\sigma_i^2][x+(1-x)\eta^2]}
 \right\rangle_{\sqrt{x}}\,dx ,
                                                                    \tag{2}\\
 |e_N(x_1,x_2)|&\le C\left(\beta^{-1/15}
 +\frac{\beta^{1/10}}{N}+\frac{M^2\beta^{2/9}}{N^2}\right).
\end{aligned}
$$
Here $A(k)$ is the free overlap singular value squared. The integral is strictly positive, finite because $A(k)$ has a quadratic zero only at $k=0$ and $0<A<1$ on an open set. The constants are independent of the two mass endpoints. To obtain the second line of (2), in (1) replace each $\sigma_i$ by $\max(\sigma_i,\eta)$ and subtract the resulting fractions. Their common-denominator numerator is exactly $\eta^2-\sigma_i^2$ when $\sigma_i<\eta$. For $x_1=0$ first integrate from $\epsilon>0$ and let $\epsilon\downarrow0$. The partition functions converge to their positive massless value at the lower endpoint by compact domination. The remainder is an integral of a nonnegative function, so its improper limit exists and is finite by (2) and the bounded first term. This retains topological zero modes at every positive mass without division by a vanishing massless density.

## Error in the computed coefficient

For $\sigma\in[\eta,1]$ the difference between the summand in (1) and $\sigma^{-2}-1$ has modulus at most $x\eta^{-4}$. It remains to estimate the normalized empirical mean of $\max(\sigma,\eta)^{-2}-1$. For $\zeta=\beta^{-1/30}$ first use the cutoff $\zeta\ge\eta$. This function has Lipschitz constant at most $2\zeta^{-3}$. By Cauchy–Schwarz and the uniform mean squared singular-value comparison, its interacting normalized trace differs from the finite free trace by at most $C\zeta^{-3}\beta^{-1/6}=C\beta^{-1/15}$. The free singular value $\sqrt{A(k)}$ is Lipschitz because it is a singular value of a smooth periodic spin matrix. Its shifted Riemann sum therefore differs from the continuum integral with cutoff $\zeta$ by at most $C\zeta^{-3}/N$. The continuum cutoff costs at most $C\zeta^2$ since the free fraction below $s$ is bounded by $Cs^4$. Restoring the interacting cutoff from $\zeta$ down to $\eta$ costs at most
$$
 2\int_\eta^\zeta t^{-3}\,
 \frac{\langle\#\{\sigma_i\le t\}\rangle_{\sqrt{x}}}{12V}\,dt
 \le C\zeta^2 .
$$
Here the uniform running count is at most $Ct^4$ throughout $[\eta,\zeta]$. Together these bounds give (2), since $(12V)/4=3V$. In particular the positive remainder gives the same limiting integral as a lower bound on the liminf of the **full** left-hand side divided by $3V(x_2-x_1)$, also when the smaller mass vanishes.

## Two strictly positive physical masses

There is also a bound on the unrescaled pressure difference per site between fixed physical masses $0<M_1<M_2$, independent of a cutoff-uniform inverse moment. Take $x_i=M_i^2/N^2$. Each positive summand of the remainder in (2) is at most $1/x$, and the expected fraction with $\sigma_i<\eta$ is at most $C\beta^{-2/9}$ uniformly in $x$. Thus its contribution divided by $V$ is bounded above by $3C\beta^{-2/9}\log(M_2^2/M_1^2)$. For all sufficiently large $N$,
$$
 0\le \frac1V\log\frac{Z_{M_2/N}}{Z_{M_1/N}}
 \le C_{M_1,M_2}\left(N^{-2}+\beta^{-2/9}\right).
$$
At the massless endpoint the $1/x$ majorant has a divergent integral. Equation (2) retains the exact finite-cutoff remainder for that endpoint. A uniform physical bound for that term or for the normalized terminal sources remains open.

Signed by OpenAI Codex.
