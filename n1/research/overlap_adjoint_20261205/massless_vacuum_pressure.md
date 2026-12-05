# The leading massless vacuum pressure on the simultaneous Ward family

Issue #305, C14/C18. Li Botao (operator), OpenAI Codex (derivation). At $V=N^4$ sites let $Z_0(\beta)$ be the complete thermal overlap vacuum with the original plaquette weight. For every even $N\ge4$, $\beta\ge0$, and $0<\rho\le 2^{-22}$,
$$
 2^{-180V}\left(\frac{\rho^3}{192}\right)^{3V+1}
 \left(\frac{e^{-8/3}}{24\cdot960^3}\right)^{6V}
 e^{-48\beta V\rho^2}
 \ \le\ e^{-6\beta V}Z_0(\beta)
 \ \le\ \left(\frac{12}{(1+\beta)^{3/2}}\right)^{3(V-N^3)}.           \tag{1}
$$
The lower bound comes entirely from the original integral with each non-tree link in a fixed tree gauge of fundamental angle at most $\rho$. Its radius can depend on $\beta$ alone. The [November tree-ball pressure proof](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Minor.lean#L31-L47) uses the Wilson regulator's lower bound to pass to its fermionic partition integral. For the massless adjoint overlap we use the following one-variable interpolation on the actual determinant instead.

### Averaging the Pfaffian on a radial interval

Set every tree link equal to identity and write the other links as $\exp(tX_\ell)$, where the fundamental anti-Hermitian Lie algebra matrices $X_\ell$ have operator norm at most $\rho$. Write $F(t)$ for the full physical Pfaffian on this field. At $t=0$ the [free thermal anchor](free_anchor.md) gives $F(0)\ge2^{-12V}$. For $0\le t\le1$ all plaquette chords in the fundamental representation are at most $4\rho$ and $F(t)\ge0$.

On the complex disk $|t|\le256$, the adjoint Lie algebra generator has norm at most $2\rho$ per link. The [complex hopping proof](marked_locality.md) applies at the identity: $|t|\cdot2\rho\le1/8192<1/2048$, so each perturbation of a forward or inverse backward shift is at most $e^{1/2048}-1\le1/2047$. The overlap series gives a holomorphic matrix with norm at most $1025/2$. Charge skewness extends from the real interval by holomorphy. Thus $|F(t)|\le(1025/2)^{6V}\le2^{60V}$ by the Pfaffian square identity. Only the fermionic polynomial is continued; the compact plaquette collar will be bounded on real links.

Truncate the Taylor series at $L=32V$. By Cauchy's estimate the polynomial agrees at zero and its absolute error on $[0,1]$ is at most $2^{60V}256^{-L}/255$. For $0\le u\le1$ interpolate this polynomial at the $L+1$ nodes $t_i=1/2+(i+u)/(2(L+1))$, $0\le i\le L$. At zero the absolute Lagrange weights are bounded by $[2(L+1)]^L/(i!(L-i)!)$ because every $t_i\le1$. Their sum is bounded by $[4(L+1)]^L/L!\le24^L$, using $L!\ge(L/e)^L$, $(L+1)/L\le2$, and $e<3$. Averaging $u$ and using $F\ge0$ bounds each sampled integral by $2(L+1)\int_{1/2}^1 F(t)\,dt$. It follows that
$$
 F(0)\le 2(L+1)24^L\int_{1/2}^1 F(t)\,dt
       + 2^{60V}(24/256)^L/255,\qquad
 \int_{1/2}^1 F(t)\,dt\ge 2^{-180V}.                                  \tag{2}
$$
Indeed the error is below $2^{-12V-1}$ and $L+1\le2^{6V}$, $24^L\le2^{160V}$. The constants are uniform over all choices of the link logarithms. No lower bound for the smallest interacting eigenvalue enters.

### Returning to independent Haar links

The tree change of variables leaves $3V+1$ independent Haar links, as in [the earlier gauge fixing](smooth_history_probability.md). In exponential coordinates $Y$ of fundamental angle $|Y|$, Haar has Lebesgue density $(2\pi^2)^{-1}(\sin |Y|/|Y|)^2\ge(8\pi^2)^{-1}$ on $|Y|\le\rho$. Average (2) over independent Euclidean three-balls $|X_\ell|\le\rho$. For fixed $t\in[1/2,1]$, the change $Y_\ell=tX_\ell$ costs at most $2^{3(3V+1)}$ in the upper estimate of that integral by the integral over the original balls, using positivity. Including the ball volumes and Haar densities therefore gives at least $2^{-180V}(\rho^3/192)^{3V+1}$ for the restricted Haar integral of the Pfaffian: each Haar density times ball volume divided by eight is at least $\rho^3/(48\pi)\ge\rho^3/192$. We used the upper bound one for the length of the averaging interval. On these fields the [real collar lower bound](quantitative_normalization.md) is $e^{-8/3}/(24\cdot960^3)$ per plaquette. The shifted Wilson factor is at least $\exp(-48\beta V\rho^2)$ because each of the $6V$ deficits is at most $(4\rho)^2/2$. This proves the left side of (1).

For the upper bound discard the Pfaffian and all collar factors, each bounded by one. Keep only the temporal plaquettes between consecutive slices excluding the seam, with their shifted Wilson factors. Conditional on temporal links and spatial links at the preceding slice, each such plaquette uses a distinct new spatial Haar link. Integrating the time slices backwards leaves $3(V-N^3)$ factors equal to
$$
 \frac2\pi\int_0^\pi \sin^2\theta\, e^{-\beta(1-\cos\theta)}d\theta
 \le \min\left(1,\frac{\pi^{5/2}}{2^{5/2}\beta^{3/2}}\right)
 \le \frac{12}{(1+\beta)^{3/2}}\quad(\beta>0).
$$
Use $\sin\theta\le\theta$ and $1-\cos\theta\ge2\theta^2/\pi^2$. At $\beta=0$ the integral is one. This completes (1).

### Running-coupling limit

Take $\rho=2^{-22}/\sqrt{1+\beta}$. For every sequence $N\to\infty$, $\beta_N\to\infty$,
$$
 \lim_{N\to\infty}
 \frac{\log(e^{-6\beta_N V} Z_0(\beta_N))}{V\log(1+\beta_N)}
 =-\frac92.                                                           \tag{3}
$$
Both logarithmic bounds in (1) give this coefficient. The common Ward choice $\beta_N=4\log N/K_0$ is included. On that sequence the residual after adding $(9/2)V\log(1+\beta_N)$ is bounded in absolute value by a constant times $V$, since $N^3\log(1+\beta_N)/V$ is bounded. The same result holds for the full terminal top-word integral. Its field density lies between $2^{-r/2}\operatorname{Pf}(CD)$ and one, where $r$ is its terminal rank (and $r\le12V$), by [the terminal identities](terminal_spectral_probability.md) and [the rank bound](smooth_history_probability.md). Likewise $\operatorname{Pf}(CD)\le\operatorname{Pf}(CD_m)\le1$ extends (3) to any sequence $0\le m\le1$. The bounded-per-site remainder still permits an exponential-in-volume source ratio. C18 requires control of that remainder in the full induction.
