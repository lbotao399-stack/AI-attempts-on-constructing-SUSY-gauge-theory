# A subextensive retained spectrum for the original physical source normalization

Issue #305, C14 and C18. Li Botao, operator. OpenAI Codex, calculation. The scalar criterion is $R_N=Z_{\rm top}/Z_0$ for the complete physical terminal word at fixed rank $r=12\cdot32^4$. On the actual Ward family of period $N=32b$ and inverse coupling $\beta=\beta_N$, this logarithmic normalization can be computed with error tending to zero by retaining at most $C V\beta^{-2/9}$ fine Dirac modes in the insertion, $V=N^4$. The common fine vacuum and the full $D$ in the undivided Pfaffian always stay in the integral.

Use the original ramp $h$ with $h(y)=1$ for $y\le M$, $h(y)=2-y/M$ for $M<y<2M$, and zero for $y\ge2M$. In this note choose the physical threshold $M=b\beta^{-1/18}/2$, so $M\to\infty$. With $h=h(b|D|)$ the number of fine singular vectors on which $h$ acts nontrivially is bounded by the number of $\sigma_i(D)\le\beta^{-1/18}$. The [running spectral counting proof](running_overlap_spectral_density.md) gives a constant $C_A$ uniform in $N$ on the energy range $\beta E\le A V$ such that
$$
 \operatorname{rank}h\le C_A V\beta^{-2/9}.                          \tag{1}
$$
Indeed choose the cell width used there, use (1) of that proof with the energy bound, and compare at $x=h_{\rm count}=\beta^{-1/18}$ in its counting inequality, where $h_{\rm count}$ denotes the additive singular-value displacement threshold. The right side there is at most a fixed multiple of $(1+A)\beta^{-2/9}$.

Integration over the complement of (1) is exponentially small **in units of the original vacuum**, after choosing $A$. In fact $T_b\le1$ and
$$
 \frac1{Z_0}\int_{\beta E>A V}dU\,\prod_\square W_\beta(U_\square)\,T_b(U)
 \le e^{-AV/2}\frac{\widehat Z_{\rm top}(\beta/2)}
                         {\widehat Z_0(\beta)}
 \le e^{(-A/2+C)V}(1+\beta)^6 .
$$
The first inequality transfers half of the Wilson exponential, retaining the original collar in both integrals and the undivided positive terminal insertion. The second uses the [running pressure bounds](running_massless_pressure.md). Thus for any fixed $\kappa>0$ one may choose $A$ and then $C_A$ so that the integral discarded by the rank criterion is at most $e^{-\kappa V}$ for all sufficiently large $N$. The pointwise bound for each undivided terminal word by $2^r3^{r/2}T_b$ extends this absolute estimate to the whole finite terminal algebra with any fine gauge spectator of norm at most one. [Full source domination](terminal_normalization_equivalence.md). The separate action-range argument in [PR #331](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/331) uses the original physical insertions; the translated-cell estimate here bounds the number of retained modes on that range.

Let $R_N^{\rm kept}$ be the integral divided by $Z_0$ of the exact filtered top density $c_b^{r/2}\operatorname{Pf}(C[D+(bc_b)^{-1}hQ_b^TQ_bh])$ on the event (1), with zero integrand on its complement. Every zero mode is retained wherever the density is kept. The omitted part of any saturated source is covered by the preceding absolute estimate. The [pointwise filter comparison](terminal_spectral_window.md) bounds the absolute log multiplicative cost on the retained set by $\delta=(r/2)\log(1+3/M)$, in the sense of two inequalities including common zeros. Thus
$$
 e^{-\delta}(R_N-e^{-\kappa V})\le R_N^{\rm kept}\le e^\delta R_N .
$$
Since $R_N\ge2^{-r/2}$, the lower bound is positive at all sufficiently large $N$ and $-\log(1-y)\le2y$ for $0\le y\le1/2$ gives
$$
 \left|\log R_N^{\rm kept}-\log R_N\right|
 \le \frac r2\log\left(1+\frac{6\beta^{1/18}}b\right)
       +2^{1+r/2}e^{-\kappa V}\ \longrightarrow\ 0 .                 \tag{2}
$$
This is a uniform approximation to the logarithm under simultaneous refinement and running coupling. The retained rank in (1) still grows without bound. A cutoff-independent upper bound for $R_N^{\rm kept}$ would give the fixed-resolution upper bound for every physical terminal word by (2).

Signed by OpenAI Codex.
