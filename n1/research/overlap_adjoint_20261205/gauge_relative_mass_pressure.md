# Gauge-relative vacuum pressure on the calibrated coupling trajectory

Issue #305, C14/C18, thermal adjoint overlap on every calibrated period $N\in6\mathbb N$. Li Botao (operator), OpenAI Codex transfer_review (integrated pressure observation), OpenAI Codex (derivation). The positive reference $Z_1$ is the original gauge partition: $D_1=1$ and its oriented Pfaffian equals one. At bare mass $m_N\downarrow0$ with $\log(1/m_N)/\beta_N\to0$, the extensive difference between the two original log partition functions has the limit
$$
 \lim_{N\to\infty}\frac{\log Z_1-\log Z_{m_N}}{3N^4}
 =-\int_{[-\pi,\pi]^4}\log(\sigma(p)^2)\,\frac{d^4p}{(2\pi)^4},       \tag{1}
$$
where $\sigma(p)$ is the singular value of the free half-normalized overlap at momentum $p$. This includes both the common logarithmic Ward family and the [regular zero-mass Ward calibration](ward_root_near_physical_coupling.md) arbitrarily close to the one-loop inverse coupling $3\log N/\pi^2$.

Indeed the [pressure comparison and action tails](massless_source_action_range.md) need only $\beta_N\ge1$ and $\log(1+\beta_N)\le N$ eventually. The same fixed action bounds and constants apply on both logarithmic families. For a general period take $\ell=\lfloor\beta_N^{1/4}\rfloor$. Divide each coordinate ring into $\lfloor N/\ell\rfloor$ consecutive intervals, all of length $\ell$ except the last whose length is $\ell+(N\bmod\ell)<2\ell$. The boundary fraction per direction is at most $1/\ell$. Each interior axial link needs at most $6\ell$ face interchanges. Average over a uniform translation of this rectangular partition as in [the bulk spectral proof](bulk_spectral_limit.md): conditional on the box offset and box identity, each swap samples a uniform translate of its face. Its bound (1) therefore holds with $3\ell$ replaced by $6\ell$. Both logarithmic families have $\ell\to\infty$, $\ell\le N$, and $\ell/\sqrt{\beta_N}\to0$. The bare-gauge tail uses the rectangular tree and temporal faces at even $N$ independently of any terminal block width. The [low-mode count](plaquette_low_mode_count.md) is fieldwise. Thus the spectral and mass estimates apply on the calibrated one-loop family as well. The interpretation of this bare slope as fixing a nonperturbative physical coupling still needs its own renormalization estimate.

Write $a=m^2$. At any fixed $0<\eta<1$ the single-Majorana derivative in equation (2) of the bulk proof converges uniformly for $\eta\le a\le1$ to the free integral of $(1-s)/(s+a(1-s))$, with $s=\sigma(p)^2$. In fact the scalar functions of $\sigma$ on this interval of $a$ have a common finite Lipschitz constant, and the uniform tail probability costs at most $2e^{-2V}/\eta$ for $V=N^4$. On $0<a\le\eta$ use the same Stieltjes inequality on the entire unit spectral interval (take $h=1$ there). This bounds the positive normalized derivative above by
$$
 4C+[2C(N^{-4}+\beta_N^{-1})+2e^{-2V}]/a .
$$
Its integral from $m_N^2$ to $\eta$ is bounded by $4C\eta$ plus the bracket times $\log(\eta/m_N^2)$, whose product tends to zero under the stated hypothesis on either logarithmic family. Integrate first on $[\eta,1]$ and then let $\eta\downarrow0$. Positivity allows interchange in the free integral, giving $-\log s$ for $s>0$. The free cumulative fraction below $s=x$ is at most $\pi^2x^2/32$ for $x<1/2$, so this logarithm is integrable, including the isolated zero at $p=0$. These bounds prove (1) with the full gauge average.

For $m_N=M/N$, $M>0$ fixed, monotonicity of $Z_m$ yields the corresponding lower limit inequality: take any $m_N'\ge M/N$ in the domain of (1). For $m=0$ the same inequality follows by monotonicity. The upper bound on the difference from integrating the low-mode estimate contains $\log(N/M)/\beta_N$ at the physical scale. This quantity does not vanish on either logarithmic family. The massless equality in (1) therefore remains open.

### Comparing two positive physical masses

For fixed $0<M_1<M_2$, integration of the same positive derivative from $M_1^2/N^2$ to $M_2^2/N^2$ gives the two-sided estimate
$$
 0\le\frac1{3V}\log\frac{Z_{M_2/N}}{Z_{M_1/N}}
 \le\frac{4C(M_2^2-M_1^2)}{N^2}
    +[2C(N^{-4}+\beta_N^{-1})+2e^{-2V}]\log(M_2^2/M_1^2).
$$
Thus the per-site log ratio tends to zero between any two strictly positive physical masses, even if the gauge-relative massless pressure has an additional extensive contribution. The bound also applies to cutoff-dependent $0<M_1\le M_2\le N$; the right side tends to zero whenever $M_2/N\to0$ and $\log(M_2/M_1)/\beta_N\to0$. The constants here are those of the integrated counting estimate and are independent of the endpoints. Setting $M_1=0$ would require integrating $1/a$ down to zero.
