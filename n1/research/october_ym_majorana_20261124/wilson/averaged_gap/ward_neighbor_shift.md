# A running energy shift at every earlier time step

Issue 149, Wilson–Majorana B08.3, input `e131db62866d97523afe831dbfd871a19accf792`. Human operator Li Botao, calculation by OpenAI Codex. Take the original signed-vacuum-normalized spin-plane Gram $G_\sigma$ on the periodic spatial torus, the original antiperiodic gluino, $m=1/2592$, $M=\log(1+m)$ and $g^2=4/\beta=K/\log N$ with fixed $K>0$ and $3\mid N$. Fix $0<p<1/66$ and put $\ell=\lfloor\beta^p\rfloor$. At every sequence of separated lags $3\le u=o(N\ell/\beta)$, uniformly in the temporal spin and unit plane vector $v$,
$$
 \liminf_{N\to\infty}\beta\left(\log\frac{v^*G_\sigma(u)v}{v^*G_\sigma(u+1)v}-M\right)
 \ \ge\ \frac1{4(1+m)} .
 \tag{1}
$$

**Proof.** Write $F(u)=v^*G_\sigma(u)v$. The positive thermal transition weights make $\log F$ convex at the separated cuts. The two original short matrices at $\ell,2\ell$ give $G_\sigma(\ell)\succeq c_mg^2\ell^{-6}e^{-M\ell}I$ and $G_\sigma(2\ell)\succeq e^{-M\ell}G_\sigma(\ell)/160$ eventually. The smallest limiting generalized eigenvalue, after removal of $e^{-M\ell}$, is $(9-\sqrt{65})/128>1/160$. The [fourth-moment comparison](positive_mass_ribbon_fourth_moment.md) supplies these anchors for the stated $p$. Convexity extends their [Gram bound (4)](positive_mass_ribbon_window.md) to every $u\ge2\ell$ before the thermal midpoint:
$$
 F(u)\ge c_mg^2\ell^{-6}e^{-Mu}160^{-(u-\ell)/\ell}.
$$
At $T=\lfloor N/2\rfloor$ the [spatial-sheet estimate (4)][sheet] for all original clover pairs gives $F(T)\le C_mg^2e^{-MT}\alpha_N^T$ with $-\beta\log\alpha_N\to1/[4(1+m)]$. The reverse arc costs at most the forward bound at this cut. Thus for $2\ell\le u<T$ the single-step secant obeys
$$
 \log\frac{F(u)}{F(u+1)}-M\ge
 \frac{-T\log\alpha_N-(u-\ell)(\log160)/\ell-6\log\ell-\log(C_m/c_m)}{T-u}.
 \tag{2}
$$
For $u<2\ell$ monotonicity of the single-step decay gives at least its value at $2\ell$. This proves (1). More generally $\beta u/(N\ell)\to\theta<\infty$ gives the lower bound $1/[4(1+m)]-2\theta\log160$. For each $c<1/[4(1+m)]$, the forward and backward inequalities give $-\partial G_\sigma(u)\succeq\sinh(M+c/\beta)G_\sigma(u)$ eventually when the neighbors are separated and $u=o(N\ell/\beta)$. Here $\partial$ is the original centered difference.

**Comparison with the compact reference.** Let $p_{\sigma,0}$ be the full divided reference square and $p_\sigma$ the physical full square. Uniformly as $s\to\infty$, $s\le N/2$,
$$
 c_m s^{-4}e^{-Ms}\le p_{\sigma,0}(s)\le C_m s^{-4}e^{-Ms}.
 \tag{3}
$$
The lower bound follows by retaining the Fourier cube in the [full mass interval calculation](reflected_mass_cap.md). For the upper bound take each nonzero spatial momentum $k$ in the centered Brillouin cube. In the [original full square](reflected_compact_endpoint_certificate.md), both clover strengths are bounded by $C|k|^2$, $|a|\le1$, and $r=\sinh\omega_b/\sinh\omega_f$ is bounded since $\omega_f\ge M>0$. The boson dispersion gives $\omega_b\ge c|k|$ by continuity on the cube and its linear limit at zero. Hence $1-e^{-N\omega_b}$ is bounded below at every nonzero mode, and $\sinh\omega_b\ge c|k|$. Bounding both thermal images by the forward image gives a contribution of absolute value at most $C_m N^{-3}|k|e^{-Ms-cs|k|}$ per mode. The shell of integer momentum labels of maximum norm $j$ has at most $Cj^2$ points and $|k|\le Cj/N$ there. Its sum costs at most
$$
 C_m e^{-Ms}N^{-4}\sum_{\substack{j\ge1\\\mathrm{momentum\ shells}}}j^3 e^{-csj/N}
 \le C'_m s^{-4}e^{-Ms},
$$
using $\sum_{j\ge1}j^3z^j=z(1+4z+z^2)/(1-z)^4$ for $0<z<1$. The compact harmonic term costs $C_mN^{-4}e^{-Ms}$. This proves (3) in the original normalization.

The positive compact square is log convex by passage to the fixed-period limit of the thermal inequality. Its backward secant from $\lfloor u/2\rfloor$ to $u$, together with (3), gives
$$
 \log[p_{\sigma,0}(u)/p_{\sigma,0}(u+1)]\le M+C_m/u
$$
for $u\to\infty$, $u+1\le N/2$. In particular, whenever $u/\beta\to\infty$ and $\beta u/(N\ell)\to0$, **each** full-spin neighboring-gap ratio satisfies
$$
 \liminf_N\beta\log
 \frac{p_{\sigma,0}(u+1)p_\sigma(u)}
      {p_{\sigma,0}(u)p_\sigma(u+1)}
 \ge \frac1{4(1+m)} .
$$
Apply (2) at all intervening lags and (3) at $u,2u$. For each fixed $c<1/[4(1+m)]$ and all sufficiently large $N$,
$$
 \frac{p_\sigma(2u)/p_\sigma(u)}
      {p_{\sigma,0}(2u)/p_{\sigma,0}(u)}\le C_m e^{-cu/\beta}.
$$
This ratio tends to zero already at $u=\lceil\beta\log\log\beta\rceil$. If the two physical-to-reference ratios at $u$ and $2u$ were both in a fixed positive compact interval, their quotient would have a positive lower bound. The two-gap comparison therefore fails in at least one of these intervals of measurement even with an arbitrary common amplitude. The argument uses the unrestricted measure. Its range ends before the required physical cut $N/3$; the sign there depends on the relative electric polarization. [Independent AI review](ward_polarization_projection_review.md)

[sheet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_endpoint_slice_shift.md
