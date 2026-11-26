# Bare Wilson bubbles on the full Bloch grid

Fix a simple gauge group, color $b$, and one bare Wilson jar $H$ satisfying $H.\mathrm{grey}$ and $H.\mathrm{fees}(\sigma,M)$ with $\sigma>0$. Use the transverse direction $te_0$ and mark $(\mathrm{coord}(1),b)$. For each of the four original second derivatives $B_v,B_g,T_v,T_g$ of the traced bubble and tadpole kernels, respectively, the source propagator and vertex bounds give a common $A\ge0$ on the full cell $(-\pi,\pi]^4$ for $0<\mu\le1$:

$$
|F(\mu,k)|\le \frac{A}{(|k|+\mu)^4},
\qquad
\int_{|k|\le\mu}|F(\mu,k)|\,d^4 k\le\frac{A}{\mu^4}\frac{\pi^2\mu^4}{2},
\qquad
\int_{(-\pi,\pi]^4\setminus\{|k|\le1\}} |F(\mu,k)|\,d^4 k\le A(2\pi)^4.
$$

Thus extending the shell $\mu<|k|\le1$ to the whole cell preserves each logarithmic coefficient. At fixed $\mu>0$ the transverse derivatives are continuous in real loop momentum. Reciprocal translation preserves the tab, both one-insertion factors and the two-insertion factor, including the shifted momentum $k+te_0$. [All-cell bounds and continuity](OctoberBareBlochCube.lean) · [Periodic source jets](OctoberBareJetGrid.lean)

At side $n$, the source $\mathrm{shop}$ averages over the $n^4$ Bloch momenta. Translating the grid by any grid point preserves this average. Every translation on the unit torus differs from one of these grid translations by at most $1/(2n)$ in each coordinate. Uniform continuity bounds the change of the average, and integration in the translation variable gives the normalized Haar integral. Consequently, separately for each trace and every fixed $0<\mu\le1$,

$$
\lim_{n\to\infty}\frac{1}{n^4}\sum_{\substack{p\in(\mathbb Z/n\mathbb Z)^4\\\mathrm{Bloch\ modes}}}
\Re F(\mu,2\pi p/n)
=\frac{1}{(2\pi)^4}\int_{(-\pi,\pi]^4}\Re F(\mu,k)\,d^4k .
$$

The limit along any diverging side sequence gives the following coefficients after division by $\log(\mu^{-1})$ and then $\mu\downarrow0$. [Continuous Bloch quadrature](OctoberContinuousBlochGrid.lean) · [Ordered grid limits](OctoberBareJetGrid.lean)

| Source trace with its displayed weight | Ordered logarithmic coefficient |
|---|---:|
| $-B_v/4$ | $-10G.\mathrm{casimir}/(24\pi^2)$ |
| $B_g/2$ | $-G.\mathrm{casimir}/(24\pi^2)$ |
| $T_v$ | $0$ |
| $T_g$ | $0$ |
| $T_v/4-T_g/2$ | $0$ |
