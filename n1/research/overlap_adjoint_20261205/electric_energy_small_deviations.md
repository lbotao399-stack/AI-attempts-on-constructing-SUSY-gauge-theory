# Weight of fields with small electric plaquette energy

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. On the original running torus, let $N=32\cdot3^j$, $V=N^4$, $\beta=4\log N/K_0$, and let $E_{\rm el}$ be the sum of the fundamental deficits $1-\operatorname{Tr}(U_f)/2$ over the $3V$ plaquettes containing the time direction. For every sequence $0<\epsilon_N\to0$, the original massless vacuum $p_0$, physical top density $T_B$ at width $B=N/32$, pure gauge density $1$, and massive vacuum $p_m$ with $0\le m\le1$ obey
$$
 \lim_{j\to\infty}
 \frac{\log\left[Z_0^{-1}\int_{\beta E_{\rm el}\le\epsilon_N V}
                            W\,d\mu_\beta\right]}
      {V\log(1/\epsilon_N)}
 =-\frac92,\qquad W\in\{p_0,T_B,1,p_m\}.
 \tag{1}
$$
Here $d\mu_\beta$ is the original gauge weight, $Z_0=\int p_0\,d\mu_\beta$, and the mass may depend on $N$. The same limit holds using each density's own normalization. Only the **sum** of the electric deficits is restricted, and all magnetic plaquettes are integrated. The [static gap theorem](static_cell_row_sharpness.md) applies on the zero-electric-energy slice with trivial temporal adjoint holonomy. Equation (1) evaluates even the larger set with arbitrarily shrinking rescaled electric energy, in units of the original vacuum.

### Sequential Haar upper bound

Remove the shared scalar $e^{6\beta V} w(1)^{6V}$ from every integral, so the gauge density becomes $\exp(-\beta E)\prod_f w(U_f)/w(1)$ for $E=S_W/4$. Each collar quotient belongs to $[0,1]$ by Cauchy–Schwarz in its convolution. All four $W$ are at most one on this support by the [mass product](spectral_mass.md) and the [rank bound for the physical coefficient](smooth_history_probability.md).

Fix all temporal links and all spatial links at time zero in product Haar measure. At each subsequent time $1,\ldots,N-1$, conditional on the preceding spatial slice, the $3N^3$ mixed plaquettes across the step are independent Haar variables. They are the images of distinct new spatial links under left and right translations and possibly inversion. Thus the deficits of all $k=3(N-1)N^3$ selected faces in product Haar measure are independent. No conditioned interacting measure is used. For one face and $u\ge1$ the Laplace integral is bounded by
$$
 \int_{SU(2)}e^{-u(1-\operatorname{Tr}U/2)}\,dU
 =\frac2\pi\int_0^\pi \sin^2\theta\,e^{-u(1-\cos\theta)}\,d\theta
 \le C u^{-3/2},
$$
by $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge2\theta^2/\pi^2$. On $\beta E_{\rm el}\le\epsilon V$, the sum of the selected deficits is at most $\epsilon V/\beta$. Multiplying its indicator by the exponential Markov majorant with $u=\beta/\epsilon$ bounds the scalar-removed restricted integral from above by
$$
 e^{CV}(\epsilon/\beta)^{3k/2},\qquad 0<\epsilon\le1 .
 \tag{2}
$$
For the unrestricted integral drop every factor except the Wilson exponent of the selected faces. It is then at most $e^{CV}\beta^{-3k/2}$.

### Joined lower bound at every shrinking radius

Fix one global spanning tree by root-frame Haar translations. Its $V-1$ links become identities, leaving $n=3V+1$ independent links with normalized Haar reference. In their Lie-algebra identity charts keep every logarithm in the ball of radius $\delta=\sqrt{\epsilon/(48\beta)}$, for $0<\epsilon\le1$. Each fundamental plaquette chord is at most $4\delta$ by telescoping the four unitary links. Hence $E_{\rm el}\le24V\delta^2\le \epsilon V/\beta$, and $\beta E\le48\beta V\delta^2\le V$. The collar quotient is bounded below by a fixed positive constant on the whole product of balls for large $N$. The Haar Jacobian per link in these coordinates also has a positive uniform lower bound.

The ordinary massless Pfaffian may have zeros in this product. For completeness take any point $X$ in its log coordinates and set $f(z)=p_0(\exp(zX))/p_0(1)$ using the holomorphic link extension, with the superscript-free notation $p_0(1)$ denoting the identity-link field. The [radial Pfaffian bound](massless_relative_pressure.md) applies in $|z|\le4$ for all $X$ here: its proof uses only a uniform bound on each link logarithm tending to zero, the free Wilson gap and the bounded average inverse free singular value. It gives $\log |f(z)|\le CV\delta$, $f(0)=1$ and $f(t)\ge0$ for $0\le t\le1$. The same Jensen zero count, disk factorization and real interval log integral there, now on $1/2\le t\le1$, give $2\int_{1/2}^1 f(t)\,dt\ge e^{-CV\delta}$. With flat Lebesgue measure on the product of balls, the change $Y=tX$ bounds $\int p_0(\exp(tX))\,dX$ above by $2^{3n}\int p_0(\exp Y)\,dY$ over the original product, by star-shapedness and positivity. Combining these inequalities and $p_0(1)\ge2^{-12V}$ from the [thermal free bound](free_anchor.md) shows that the restricted vacuum integral, with the common scalar removed, is at least
$$
 e^{-CV}(\epsilon/\beta)^{3n/2}.
 \tag{3}
$$
The other densities obey $p_m\ge p_0$, $1\ge p_0$ and $T_B\ge 2^{-r/2}p_0$ at fixed terminal rank $r=12\cdot32^4$, by [terminal positivity](terminal_spectral_probability.md). They have the same lower bound after changing $C$. Taking $\epsilon=1$ also gives the unrestricted lower bound $e^{-CV}\beta^{-3n/2}$ for each normalization.

Divide (2) and (3) by the opposite unrestricted bounds. With $\epsilon=\epsilon_N$, the log ratio in (1) lies in
$$
 \left[
 -\frac{3n}{2}\log(1/\epsilon)-CV-\frac{3(n-k)}{2}\log\beta,\quad
 -\frac{3k}{2}\log(1/\epsilon)+CV+\frac{3(n-k)}{2}\log\beta
 \right] .
$$
Since $n-k=3N^3+1$, $(n-k)\log\beta/V\to0$ and $n/V,k/V\to3$. This proves (1), also for the normalized top law. In particular for $\epsilon_N=N^{-\alpha}$ with any fixed $\alpha>0$, the logarithm of the discarded complete top coefficient in vacuum units divided by $V\log N$ tends to $-9\alpha/2$. The physical C14 ratio on the complement remains open.
