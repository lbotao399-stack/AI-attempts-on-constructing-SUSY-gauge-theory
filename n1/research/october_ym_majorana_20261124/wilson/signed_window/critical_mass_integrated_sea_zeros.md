# Integrated Wilson mass zeros throughout the critical-size band

For Li Botao, independent calculation by OpenAI Codex. On the original thermal Wilson–Majorana torus let $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, and $Z(m)$ be its oriented partition. Write $A$ for the [massless scalar tangent](signed_mass_vacuum_response.md),
$$
 A=6\int_{[-\pi,\pi]^4}
 \frac{W(p)}{W(p)^2+\sum_{\mu\;\mathrm{coordinate\ axes}}\sin^2p_\mu}
 \frac{d^4p}{(2\pi)^4},\qquad
 W(p)=\sum_{\mu\;\mathrm{coordinate\ axes}}(1-\cos p_\mu).
$$
For every fixed $M>0$, uniformly at real $|m|\le M/\beta$,
$$
 \left|V^{-1}\partial_m\log Z(m)-A\right|
 \le C_{K,M}\beta^{-1/2}(1+\log\beta).                                    \tag{1}
$$
For all sufficiently large $N$, the actual signed partition has no zero in
$$
 |z-m|\le r_N,\qquad
 r_N=\frac{c_{K,M}\sqrt\beta}{V(1+\log\beta)}.                            \tag{2}
$$
Every normalized finite Grassmann source over this same partition is holomorphic throughout the union of these disks.

**Real pressure and comass.** Use the real variable $s=\log(1+m)$ and let
$$
 L(s)=V^{-1}\log[Z(e^s-1)/Z(0)] .
$$
The [radial transfer inequality](wilson_complex_sea_sector.md) gives convexity of $L$. The [anchored absolute-comass upper bound (5)](critical_mass_anchored_normalization.md) at row degree zero gives, uniformly on $|s|\le(M+4)/\beta$,
$$
 L(s)\le A(e^s-1)+ C_{K,M}\beta^{-3/2}(1+\log\beta).
$$
The harmless additive $V^{-1}\log2$ has been absorbed into the error. Since $L(0)=0$, convexity gives $L(s)\ge-L(-s)$. Since $e^s+e^{-s}-2=O_M(\beta^{-2})$ on this interval, it follows that
$$
 |L(s)-A(e^s-1)|\le C_{K,M}\beta^{-3/2}(1+\log\beta).                    \tag{3}
$$
For $h=1/\beta$ sandwich $L'(s)$ between the finite differences on $[s-h,s]$ and $[s,s+h]$. Their comparison slopes for $A(e^s-1)$ differ from $A e^s$ by at most $C h$. By (3), $|L'(s)-Ae^s|\le C_{K,M}\beta^{-1/2}(1+\log\beta)$ on the contracted interval. Since $L'(s)=e^s V^{-1}\partial_m\log Z(e^s-1)$ this proves (1), with room in the mass band.

At every prescribed real mass in the band, (3) substituted in the same anchored estimate (5) also gives the actual $2k$-row absolute comass integral $Z_{F_k(m)}$ the upper bound
$$
 Z_{F_k(m)}/Z(m)\le 2\beta^k
                  \exp[C_{K,M}V\beta^{-3/2}(1+\log\beta)],\qquad k=o(V).
                                                                            \tag{4}
$$
At $k=0$ the numerator is the absolute vacuum. No condition on the sign of a gauge-fiber Pfaffian or on the negative one-loop pole coefficient is used.

**Complex pressure.** For complex $\zeta$ with $|\zeta|\le(2\beta)^{-1}$ put $x=|1+m+\zeta|-1$. Then $|x-m|\le|\zeta|$ and
$$
 0\le x-m-\operatorname{Re}\zeta
  =\frac{(\operatorname{Im}\zeta)^2}
  {|1+m+\zeta|+1+m+\operatorname{Re}\zeta}\le C|\zeta|^2 .
$$
The radial inequality is $|Z(m+\zeta)|\le Z(x)$. Integration of (1) on the real segment between $m$ and $x$ gives
$$
 \left|e^{-AV\zeta}\frac{Z(m+\zeta)}{Z(m)}\right|
 \le\exp\!\left[C_{K,M}V
   \left(|\zeta|\beta^{-1/2}(1+\log\beta)+|\zeta|^2\right)\right].        \tag{5}
$$
The entire function on the left inside the modulus equals one at $\zeta=0$. Choose $c_{K,M}>0$ so that the right side on $|\zeta|\le 8r_N$ is at most two for all sufficiently large $N$. Cauchy's coefficient bound now gives
$$
 \left|e^{-AV\zeta}\frac{Z(m+\zeta)}{Z(m)}-1\right|
 \le \frac{2|\zeta|}{8r_N-|\zeta|},\qquad |\zeta|<8r_N.                  \tag{6}
$$
This proves (2), gives uniform convergence to one on $|\zeta|=o(r_N)$, and bounds the centered analytic logarithm by a fixed constant on $|\zeta|\le 2r_N$. Cauchy's estimate for that logarithm yields
$$
 |\partial_m^2\log Z(m)|\le C_{K,M}V^2(1+\log\beta)^2/\beta .
$$
In the original mass variable, convexity states
$(1+m)^2\partial_m^2\log Z(m)+(1+m)\partial_m\log Z(m)\ge0$.

**Larger disks for most real masses.** Fix $0<\eta<1$. Outside a subset of $[-M/\beta,M/\beta]$ of relative Lebesgue length at most $\eta$, the disk (2) can be enlarged to radius
$$
 c_{K,M}\frac{\sqrt{\eta}}{\sqrt{V}\,\beta^{1/4}\sqrt{1+\log\beta}}.      \tag{7}
$$
To see this, take the corresponding real $s$-interval $I$ and enlarge it by $1/\beta$ at both ends. On the enlarged interval (1) bounds the variation of the monotone $L'$ by $C_{K,M}\beta^{-1/2}(1+\log\beta)$, including the variation of $Ae^s$. For $0<R\le1/\beta$ let $D_R(s)=L(s+R)+L(s-R)-2L(s)$. By the integral representation of the convex second difference,
$$
 \int_I D_R(s)\,ds
 =\int_I\int_{-R}^{R}(R-|u|)L''(s+u)\,du\,ds
 \le C_{K,M} R^2\beta^{-1/2}(1+\log\beta).
$$
For each such $s$, the centered entire function
$$
 H_s(w)=e^{-VL'(s)w}\frac{Z(e^{s+w}-1)}{Z(e^s-1)}
$$
satisfies $H_s(0)=1$. Radial domination and convexity give
$\log |H_s(w)|\le V D_R(s)$ on $|w|\le R$: the real tangent remainders at both endpoints are nonnegative and sum to $D_R(s)$. The subset on which $V D_R(s)>\log2$ has length at most $C_{K,M}VR^2\beta^{-1/2}(1+\log\beta)$. Since $|I|\ge M/\beta$ for large $N$, choose $R$ to be a sufficiently small constant times the right side of (7). The exceptional fraction in $s$ is then at most $\eta/2$. The change $m=e^s-1$ has derivative between $1/2$ and $2$ and derivative ratio below two on $I$ for large $N$, so the exceptional fraction in $m$ is at most $\eta$. At every other center $|H_s(w)|\le2$ on $|w|\le R$, and the same Cauchy argument gives $H_s(w)\ne0$ on $|w|\le R/5$. For $|z-m|\le R/20$, the principal logarithm $w=\log(1+(z-m)/(1+m))$ is in that disk for large $N$. Absorbing the numerical factors in $c_{K,M}$ gives (7). The exceptional set may contain a prescribed real Ward mass.
