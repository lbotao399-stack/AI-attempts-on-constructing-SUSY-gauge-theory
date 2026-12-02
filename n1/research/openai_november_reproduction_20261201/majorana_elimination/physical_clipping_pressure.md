# Pressure of the clipped Wilson spectrum at the physical mass

Keep the original thermal $N^4$ torus, $V=N^4$, $\beta=4\log N$, and $|m|\le1/2592$. For $0<a\le1$ let $Z_{\rm clip}(a)$ be the original gauge integral with each singular value below $a$ replaced by $a$ in the magnitude of the Majorana Pfaffian, counted once per pair. The [pointwise source estimate](physical_clipped_source_locality.md) uses this partition at $a=4s$. The Wilson symbol at flat momentum $p$ has positive singular value
$$
 \sigma_m(p)=
 \left[(m+\sum_{\mu\ \mathrm{axes}}(1-\cos p_\mu))^2+
                   \sum_{\mu\ \mathrm{axes}}\sin^2p_\mu\right]^{1/2}.
$$
Write $\log_+(x)=\max(0,\log x)$. Uniformly throughout the stated mass and clip ranges,
$$
 \left|\frac1V\log\frac{Z_{\rm clip}(a)}{Z_m}
   -\frac{6}{(2\pi)^4}\int_{[-\pi,\pi]^4}
             \log_+\!\frac{a}{\sigma_m(p)}\,d^4p\right|
     \le C(\beta^{-1/5}+N^{-1}).                                       \tag{1}
$$
The integrable logarithm at $m=0,p=0$ is understood by integration away from the point. The six is the number of Majorana singular pairs per flat momentum.

Take $r=\beta^{-1/20}$. The [signed pressure estimates (1)–(6)](endpoint_pfaffian_pressure.md) give $0\le V^{-1}\log[Z_{\rm clip}(r)/Z_m]\le C(\beta^{-1/5}+N^{-1})$ and a flat clipping error per site at $r$ at most $Cr^4$. Under every clipped probability at threshold at most one, the mean Wilson energy is at most $CV/\beta$. Indeed its weight is at most $e^{CV}$, its partition at stiffness $\beta$ is at least $Z_m\ge e^{-CV}Z_{\rm g}$, and the pure partition ratio between $\beta/2$ and $\beta$ is at most $e^{CV}$. Jensen applied with the clip held fixed gives the mean bound. The tree comparison with box size $\lfloor\beta^{1/4}\rfloor$ therefore costs at most $CV\beta^{-1/4}$ in mean trace norm against the flat Wilson matrix after its gauge change.

For $a\ge r$ take $f(x)=\log[\max(a,x)/\max(r,x)]$ on $x\ge0$. Its Lipschitz constant is at most $1/r$. If $H_a$ denotes the clipped physical weight, Jensen in the two positive laws gives
$$
 \mathbb E_r\log(H_a/H_r)
 \ \le\ \log[Z_{\rm clip}(a)/Z_{\rm clip}(r)]
 \ \le\ \mathbb E_a\log(H_a/H_r).
$$
On either side, Mirsky's trace-norm inequality applied to $f$ compares the mean to its flat value within $CV\beta^{-1/4}/r$. Adding the already bounded cost at $r$ proves (1) with the flat thermal grid sum. For $a<r$ both the normalized log partition and the grid sum are nonnegative and bounded by their values at $r$.

To pass to the integral, $\sigma_m(p)\ge c|p|$ by the exact Wilson-square identity in the same source, with centered periodic coordinates. The gradient of the norm of the flat five-component symbol has magnitude bounded by a constant wherever it is differentiable. Hence $\log_+(a/\sigma_m)$ is locally Lipschitz away from the origin with gradient bounded by $C/|p|$. Summing the mean-value errors over grid cubes away from an $O(1/N)$ ball costs at most $C/N$ by the four-dimensional shell count. The remaining cubes cost $CN^{-4}\log(2N)$ using integrability and the thermal offset $|p|\ge\pi/N$ at sample points. This proves (1).

## The threshold at the negative endpoint

At fixed $m=-d$, $0<d\le1/2592$, $\sigma_{-d}$ has its unique minimum $d$ at $p=0$. Thus the limiting pressure in (1) is strictly positive for $a>d$ and zero for $a\le d$. For $\Delta=a^2-d^2\downarrow0$ with $\beta^{-1/5}=o(\Delta^3)$,
$$
 \lim_{N\to\infty}\frac{\log[Z_{\rm clip}(a)/Z_m]}{V\Delta^3}
      =\frac{1}{32\pi^2d^2(1-d)^2}.                                    \tag{2}
$$
Indeed $\sigma_{-d}^2=d^2+(1-d)|p|^2+O_d(|p|^4)$. At $p=(\Delta/(1-d))^{1/2}y$, the clipped log divided by $\Delta$ tends to $(1-|y|^2)_+/(2d^2)$. The support stays in a fixed ball and the scaled integrand is uniformly bounded. The radial integral of $(1-|y|^2)_+$ in four dimensions is $2\pi^2(1/4-1/6)=\pi^2/6$. Substituting in (1) proves (2), including $d=1/2592$. Below threshold, (1) controls the cost per site. The Ward application at lag $N/3$ needs the cost on the smaller scale $N$.

For a running threshold $a\to0$ with $\beta^{-1/5}=o(a^4)$ and $m/a\to u$, substitute $p=ay$ in the same integral. Its support lies in a fixed ball and the logarithm is dominated there by $\log_+(C/|y|)$. For $|u|\le1$ put $v=u^2$. The integrated result is
$$
 \lim_{N\to\infty}\frac{\log[Z_{\rm clip}(a)/Z_m]}{Va^4}
   =\frac{3}{64\pi^2}\left(1-4v+3v^2-2v^2\log v\right).
                                                                            \tag{3}
$$
Here $v^2\log v=0$ at zero. The limit is zero for $|u|>1$. To obtain (3), integrate the four-ball counting volume below scaled singular value $t$, which equals $\pi^2(t^2-v)_+^2/2$, against $dt/t$ from zero to one. At $m=o(a)$ the coefficient is $3/(64\pi^2)$. These are costs of clipping the actual physical spectrum; a relative sign estimate at the fixed negative endpoint is still required.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [2c842ca9][input]. Distinct OpenAI Codex AI review and contributions by `transfer_review` on the two positive laws, the flat thermal grid error, the edge coefficient and the crossover integral. [Exact radial and matrix replay](check_physical_clipped_source_locality.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2c842ca9a2b84d9343d9da103dda82047238c995
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
