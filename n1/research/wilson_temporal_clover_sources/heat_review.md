# Site rows down to the spectral threshold

Independent check by OpenAI Codex. Use the Wilson scalar form $K=\operatorname{Re}D_W(0)$, the good event $G=\{K>u I\}$, the bad-set probability bound $\eta$ for every fixed coordinate minor, and the positive gap $b=m+u$ of [the compact Ward proof, §4](../wilson_compact_ward_root/README.md). Put $V=N^4$ and let $x,y$ be lattice sites. The following estimates are uniform over the links in $G$.

For spectral values $s\in[0,2u]$ one has $1\le e^{2-s/u}$. The diagonal of $e^{-K/u}$ is bounded by the periodic scalar heat kernel by the nearest-neighbor path expansion and unitary parallel transport in the spin seam. In each axis $1-\cos(2\pi n/N)\ge8n^2/N^2$ for centered integers $n$. Integrating the decreasing Gaussian on the positive half-line gives

$$
\|[\mathbf1_{[0,2u]}(K)]_{xx}\|
\le e^2\left(N^{-1}+\sqrt{\pi u/8}\right)^4
\le8e^2(V^{-1}+\pi^2u^2/64).
$$

For $s\ge2u$, $s+m\ge s-u\ge s/2$. If $uV\ge1$, $2/s\le3/(s+1/V)$. The periodic scalar diagonal of $(K+1/V)^{-1}$ is uniformly bounded by Eq. (4) of [the source estimate](../wilson_temporal_clover_sources/README.md). Spectral splitting gives

$$
\|[(K+m)^{-1}]_{xx}\|
\le C+\frac{8e^2(V^{-1}+\pi^2u^2/64)}{b}.
$$

The period condition $N>2\lceil u^{-1/2}\rceil+2$ implies $V^{-1}<u^2/16$. For each fixed $c>0$, the right side is uniform down to $m=-u+c u^2$. At the endpoint $b=0$ the reciprocal bound above is unavailable.

Write $f(x)=\log(1+b/16)\,d(x,y)$, with $d$ the periodic nearest-neighbor distance. Multiplication by $e^f$ conjugates the eight hopping terms by factors differing from one in modulus by at most $b/16$. The spin projectors and transported shifts have norm at most one. Hence, for $H=K+m$,

$$
\|e^fD_W(m)e^{-f}-D_W(m)\|\le b/2,
\qquad \operatorname{Re}(e^fD_W(m)e^{-f})\ge H/2.
$$

Accretivity after congruence by $H^{-1/2}$ bounds $\|H^{1/2}e^fD_W(m)^{-1}e^{-f}H^{1/2}\|$ by two. Compressing the two outside factors $H^{-1/2}$ at $x,y$ and using the last diagonal estimate gives

$$
\|[D_W(m)^{-1}]_{xy}\|
\le 2\left[C+8e^2(V^{-1}+\pi^2u^2/64)/b\right]
               e^{-d(x,y)\log(1+b/16)}.
$$

Each Wick matching of bare coordinates in two odd clusters at support distance $d$ has a crossing of length at least $d$. This applies to each of the bare coordinate minors separately. Consequently $\int_{G^c}|J|\le\eta(1-\eta)^{-1}\int_G|J|$ retains the crossing exponential for each such minor $J$. Restore bounded gauge coefficients on the exceptional set by their suprema; curvature normalization costs $g^{-s}$ for $s$ clovers. On $G$, signed vacuum orientation is positive. Cauchy–Schwarz for at most two curvature factors uses the absolute vacuum law. The positive spacetime tilt there has denominator $Z_{\rm abs}\ge Z_m$; the bounded Pfaffian and the pure one-plane tilt bound therefore prove $\mathbb E_{\rm abs}|F_{\mu\nu}|^2\le Cg^2$ at any signed bare mass on the original interval. Dividing by the physical partition in the good-event window costs at most $(1-2\eta)^{-1}$. The bounded normalized cluster estimate therefore retains the exponential also on bad fields after integration when $b\ge c u^2$ and $\eta/g^s$ is bounded. This does not require a pointwise inverse on bad fields.
