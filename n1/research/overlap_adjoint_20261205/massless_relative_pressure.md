# The massless vacuum and full terminal source have the free bulk pressure relative to the gauge law

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, derivation. Main input `e05c189cb8ded6481b8436b9335dc703c5a62e45`. Work on the original massless thermal family $N=32b$, $b=3^j$, $V=N^4$, $\beta=4\log N/K_0$. Write $p(1)>0$ for the identity-link massless Pfaffian, $Z_1$ for the pure gauge integral, and $Z_{\rm top}$ for the complete physical terminal insertion at its original strength. For any fixed physical upper mass $M>0$, at every sufficiently large $N$,
$$
 \left|\log\frac{Z_0}{p(1)Z_1}\right|
 +\left|\log\frac{Z_{\rm top}}{p(1)Z_1}\right|
 +\sup_{0\le m\le M/N}\left|\log\frac{Z_m}{p(1)Z_1}\right|
 \le C_M V\beta^{-1/40}.                                             \tag{1}
$$
In particular the pressure per site relative to pure gauge has the same limit at the **original zero mass** as at slowly vanishing positive masses. With $A(k)$ the free overlap singular value squared, for $Z$ equal to any of the three integrals in (1),
$$
 \lim_{j\to\infty}\frac{\log(Z/Z_1)}{3V}
 =\frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}\log A(k)\,d^4k.              \tag{2}
$$
All cutoff, Wilson and collar constants in the integrals agree. The earlier [positive-mass pressure theorem](gauge_relative_mass_pressure.md) requires $\log(1/m_N)/\beta_N\to0$ for its lower estimate.

## The vacuum on real rays in the joined chart

Use the rooted forest, the star-shaped domain, and the internal Gaussian reference integral of [the open box comparison](open_box_pressure.md). The bound on every fine link logarithm in this frame is $d=C_0\lfloor\beta^{1/32}\rfloor\beta^{-2/5}$. Given any log configuration $X$ there, put $U_e(z)=\exp(z X_e)$ and use $\exp(-zX_e)$ in each backward shift. In $|z|\le4$, the shifted adjoint matrices differ from identity by at most $e^{8d}-1$ in norm. The fixed stencil, free Wilson gap $H(0)^2\ge1$, and $\|H(0)\|\le7$ give $\|H(z)-H(0)\|\le Cd$ and $\|H(z)^2-H(0)^2\|\le Cd<1/2$. The identity
$$
 (H(z)^2+t^2)^{-1}-(H(0)^2+t^2)^{-1}
 =-(H(z)^2+t^2)^{-1}[H(z)^2-H(0)^2](H(0)^2+t^2)^{-1}
$$
bounds the difference by $Cd(1/2+t^2)^{-1}(1+t^2)^{-1}$ for real $t\ge0$. Inserting this in the integral for $H(z)(H(z)^2)^{-1/2}$ gives a holomorphic continuation of the donor overlap with $\|D(z)-D(0)\|\le Cd$ on this disk. The charge-skew identity continues from the real interval. [November overlap, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63) · [Previous radial estimate](running_massless_pressure.md).

The singular values of this complex matrix are bounded above in increasing order by $\sigma_i(1)+Cd$, where $\sigma_i(1)$ are the free thermal singular values. The free spectrum has gap at least $1/N$ and its fraction below $s$ is at most $C(s+1/N)^4$; the free symbol has a unique quadratic zero in $A$ and the temporal grid is antiperiodic. Thus $(12V)^{-1}\sum_i\sigma_i(1)^{-1}\le C$ by layer integration. Consequently the normalized holomorphic function $f(z)=\operatorname{Pf}(CD(U(z)))/p(1)$ obeys
$$
 f(0)=1,\qquad
 \log |f(z)|\le\tfrac12\sum_{i\ {\rm free\ modes}}
             \log(1+Cd/\sigma_i(1))\le C V d .
$$
For real $0\le z\le1$, $f(z)\ge0$. This relative upper bound is essential for controlling the real-line integral to an error small per site.

Take $a=\beta^{-1/32}$. Jensen's formula on a zero-free circumference of radius between $7/2$ and $4$ bounds the number of zeros in $|z|\le3$ by $C V d$. Remove the zeros inside a zero-free circumference of radius $R\in(2,3)$ by disk Blaschke factors as in [the pressure ray lemma](running_massless_pressure.md). The remaining holomorphic quotient has modulus at most $e^{CVd}$ and modulus at least one at zero. Harnack's inequality bounds its log modulus below by $-CVd$ on $[0,1]$. Each removed factor for a zero $u$ has modulus at least $|t-\operatorname{Re}u|/4$ there. The mean of its logarithm on $1-a\le t\le1$ is at least $\log a-C$, by an affine rescaling to a unit interval. Jensen's inequality for the normalized interval therefore gives
$$
 \frac1a\int_{1-a}^1 p(U(t))\,dt
 \ge p(1)\exp[-CVd(1+|\log a|)] .                                   \tag{3}
$$
Bounds are uniform in the actual link directions. Along the real interval the complete Pfaffian may vanish.

Integrate (3) on the joined domain with its Gaussian reference, comprising $\exp[-\beta\|BX\|_2^2/2]$ on the internal edges and the product densities $J_0$ on every independent edge. In the left side change $Y=tX$ at fixed $t$. The image belongs to the same domain. The Jacobian costs at most $(1-a)^{-12V}$ and the quadratic weight at $Y/t$ is at most the weight at $Y$. Equations (2)–(3) of the open box comparison now imply
$$
 Z_0\ge p(1)Z_1\exp[-CV\beta^{-1/40}] .
$$
Indeed $a+d(1+|\log a|)+\beta d^3+d+d^2+\beta^{-1}\le C\beta^{-1/40}$, in addition to the gluing price. All other field sectors remain in $Z_0$. Since $p_m\ge p$ for $0\le m\le1$ and $T_b\ge2^{-r/2}p$ for the complete terminal rank $r=12\cdot32^4$, this also provides both other lower bounds up to the fixed factor. [Positive mass product](spectral_mass.md) · [Terminal lower bound](terminal_spectral_probability.md).

## Upper bounds on the full field space

Write $\eta=\beta^{-1/30}$. On $\beta E\le A_0 V$, where $E=S_W/4$ and $A_0$ is any fixed constant, the [translated-cell estimate](running_overlap_spectral_density.md) gives normalized root-mean-square singular-value displacement from the free spectrum at most $C_{A_0}\beta^{-1/6}$, by taking the cell width to be the largest power of three at most $\beta^{1/3}$. The logarithm with cutoff $\log\max(s,\eta)$ is $\eta^{-1}$-Lipschitz. On the free grid the cost per mode of this cutoff is at most $C\eta^4$ by the free count and its thermal gap. Hence on that whole shell,
$$
 \frac12\sum_{i\ {\rm fine\ modes}}\log\max(\sigma_i(U),\eta)
 \le\log p(1)+ C_{A_0}V\big(\eta^4+\eta^{-1}\beta^{-1/6}\big).
                                                                    \tag{4}
$$
This is a fieldwise estimate including singular configurations. The vacuum is at most the exponential of the left side. For the top density the same capped product costs at most the additional factor $\eta^{-r/2}$ by the [ordered-rank bound](running_uncapped_logarithmic_spectrum.md). For $p_m$ it costs at most $\exp(3Vm^2/\eta^2)$ by the positive product and $\log(1+y)\le y$. Each extra log cost is bounded by $C_M V\beta^{-1/40}$ on the stated family. The pure gauge probability of the discarded shell complement is at most $e^{-cV}$ with arbitrarily large fixed $c$ by taking $A_0$ large in the [pressure energy bound](running_massless_pressure.md); the same pure-gauge upper and lower partition bounds apply since $p\le1$. The densities $p_m$ and $T_b$ are at most one everywhere on the support. Choose $c>12\log 2+1$ and use the [free bound](free_anchor.md) $p(1)\ge2^{-12V}$. Thus even the discarded absolute integral divided by $p(1)Z_1$ is at most $e^{-V}$. This proves the upper estimates in (1).

Finally $\log p(1)/(3V)$ is the thermal grid mean of $\log A$. Truncate its singularity at fixed positive momentum distance, take the Riemann limit, then remove the cutoff using the same free grid count; the continuous momentum integral has the same bound. This gives (2). In particular $\log(Z_{\rm top}/Z_0)/V\to0$. A bound on $\log(Z_{\rm top}/Z_0)$ independent of $V$ is still required at this physical resolution.

Signed by OpenAI Codex.
