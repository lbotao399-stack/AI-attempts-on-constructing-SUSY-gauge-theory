# Exact topological-sector rate of the massive native theory at physical logarithmic running

Use either native action on the periodic torus, the actual positive Majorana proper-time weight $\mathcal W(\not D+m_N)$, fine mass $0<m_N\le1$, $V=N^4$, and $g_N^2=K/\log N$. Suppose the original [complete-source exact-charge rate](arbitrary_terminal_charge_density.md) and its [vanishing relative excess](sector_self_duality_force.md) hold for the prescribed nonzero $q_N$, with $Vg_N^2=o(|q_N|)$ and $g_N^2|\log m_N|$ bounded. This includes the unconditioned range $Vg_N^2\ll|q_N|\ll V$. For the original **massive** gauge probability of this exact unconditioned sector,
$$
 \frac{g_N^2}{|q_N|}\log\Pr_{m_N,g_N}\{q=q_N\}
       =-8\pi^2-2g_N^2|\log m_N|+o(1).                               \tag{1}
$$
The same formula holds for the massive sector density at the prescribed terminal links whenever the corresponding complete-source numerator rate is against the original unconditioned massless partition, keeping the massive denominator unconditioned. At fixed physical mass $M>0$, $m_N=\ell M/N$, (1) tends to $-8\pi^2-2K$. Under the massive law conditioned on the indicated sector and terminals, $X/|q_N|\to0$ in every positive moment, and the original unshifted [wrong-chirality spectral count](subextensive_logarithmic_gluino_count.md) and [zero-mode spatial profile](subextensive_logarithmic_gluino_profile.md) hold there with their stated scales and phase uniformity.

**Subtracting exactly the index.** Let $H_{\rm opp}(t)$ denote the trace of the unshifted squared Dirac heat kernel on opposite chirality, including all accidental zeros. The full trace is $4|q|+2H_{\rm opp}(t)$ by index pairing. In the original positive Majorana proper-time normalization the long-time part of $\log\mathcal W(\not D+m)$ is minus one quarter of the full trace integrated against $e^{-tm^2}\,\mathrm dt/t$ from one to infinity. Its short-time subtracted integral costs at most $CV$ in either direction, uniformly for $m\le1$. Since $\int_1^\infty e^{-tm^2}\,\mathrm dt/t=2|\log m|+O(1)$ uniformly in that range and $|q|\le CV$, this gives
$$
 \log [m^{-2|q|}\mathcal W(\not D+m)]
       =-\tfrac12\int_1^\infty e^{-tm^2} H_{\rm opp}(t)\,\frac{\mathrm dt}t+O(V).
$$
This expression has a uniform upper bound $CV$ on every configuration. Along near-minimizing sequences the [magnetic count](subextensive_logarithmic_gluino_count.md) implies $H_{\rm opp}(t)\le C(1+R_N+Vt^{-2})$ with $R_N=o(|q|)$. Explicitly $R_N$ is the squared potential error of that proof, bounded by $C S_g$ on all configurations. Integration gives the lower bound $-C[V+(1+R_N)(1+|\log m|)]$ for the left side. No lower spectral gap or genericity of the kernel enters. [Positive massive proper-time convention](../../../../sector_mass_matching.md) · [Local heat subtractions](../../../../fermion_refinement.md)

**Comparing actual weights.** On the original full cell-source probability in this charge sector the action-excess tail gives $X/|q|\to0$ in probability, hence $R_N/|q|\to0$ in probability. There exists a deterministic $\delta_N\downarrow0$ for which $R_N\le\delta_N|q|$ has probability tending to one. The full cell weight $\mathcal W(L)$ lies between $e^{-CV}$ and $e^{CV}$. Dividing the last bounds by it and integrating against that sector probability gives
$$
 \frac{g_N^2}{|q|}\log
 \frac{\int_{q}e^{-S_g/g_N^2}m_N^{-2|q|}\mathcal W(\not D+m_N)\,\mathrm dH}
      {\int_{q}e^{-S_g/g_N^2}\mathcal W(L)\,\mathrm dH}\longrightarrow0 .
$$
Indeed the errors are bounded in this scale by $C[g_N^2V/|q|+(|q|^{-1}+\delta_N)g_N^2(1+|\log m_N|)]$ on the lower event and $C g_N^2 V/|q|$ for the upper. All Haar integrals use precisely the same unconditioned or specified terminal fiber in numerator and denominator. Thus the known exact-charge rate against the unconditioned massless vacuum is shifted by the explicit index mass term alone.

For the full unconditioned massive partition $Z_m$, the soft independent plaquette integration and the unrestricted massive heat upper give $Z_m\le (C g)^{9V-9}$ on both actions. Its lower bound is $Z_m\ge Z_{m,0}\ge e^{-CVm^2} Z_0$ by the charge-zero relative mass-derivative inequality, which uses only the common fermion weight and holds under either gauge action. Also $Z_0\ge(cg)^{9V+3}(g/N)^{60}$ by the [vacuum Haar estimate](../../../../sector_normalization.md). These give $(g_N^2/|q|)|\log(Z_m/Z_0)|\to0$ under the same hypotheses. This proves (1) with the full physical massive normalization.

After fixing charge, the factor $m^{2|q|}$ cancels. Relative to the normalized complete cell-source law the massive density is bounded above by $\exp[o(|q|/g_N^2)]$ uniformly, by the global numerator upper and the preceding normalization lower. Thus fixed strictly positive excess fractions retain exponentially small probability under the massive law. More explicitly the original full-source exponential-moment estimate for $X/(2g_N^2)$ has normalized log $o(|q|/g_N^2)$ under its stated hypotheses; the same is true under the massive law by this uniform density bound. Markov integration gives $X/|q|\to0$ in every fixed positive moment there. The bounded scalar error $R_N\le C S_g$ and the deterministic count and spatial results then transfer all their normalized positive-moment conclusions to these genuine massive-theory sectors.
