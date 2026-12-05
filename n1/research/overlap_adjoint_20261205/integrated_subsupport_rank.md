# Integrated physical low-mode count below the support bound

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, calculation. On the logarithmic Ward family let $V=N^4$, $\eta=\beta^{-1/30}$ and let $\sigma_i$ be the increasing singular values of the actual massless overlap. The [new relative pressure estimate](massless_relative_pressure.md) improves the usable rank in the complete terminal integral to
$$
 r+C_\alpha\frac{V\beta^{-1/40}}{\log N},\qquad 0<\alpha<1,          \tag{1}
$$
with a spectral cutoff at $N^{-\alpha}$ and a vanishing **absolute** cost in the original vacuum normalization for the excluded configurations. Here $r=12\cdot32^4$ is the fixed terminal rank. Since $\beta=4\log N/K_0$, the additional rank in (1) is $o(V/\beta)$. The previous [fieldwise construction](physical_low_mode_multiplicity.md) attains order $V/\beta$ on open sets of positive vacuum probability. The present estimate bounds their contribution after integration.

## Compensation of the bulk determinant in the count

For $h=N^{-\alpha}$ let $K_h=\#\{i:\sigma_i\le h\}$. At large $N$, $h<\eta$. If $K_h>r+k$, the [ordered finite-rank bound](running_uncapped_logarithmic_spectrum.md) implies
$$
 T_b\le
 \eta^{-r/2}(h/\eta)^{k/2}
      \prod_{i\ {\rm fine\ modes}}\max(\eta,\sigma_i)^{1/2}.          \tag{2}
$$
Indeed the ordered bound first drops $r$ factors of the vacuum product. In the remaining product at least $k$ factors cost at most $(h/\eta)^{1/2}$ relative to capping at $\eta$, while restoring the first $r$ capped factors costs at most $\eta^{-r/2}$. All zero strata are included. The pure-gauge expectation of the capped product is at most $p(1)\exp(CV\beta^{-1/40})$. Use (4) of the relative pressure proof on the energy shell and the trivial upper bound one off it with arbitrarily large exponential tail rate there. The **original** $Z_0/Z_1$ is at least $p(1)\exp(-CV\beta^{-1/40})$. Hence (2), integrated and divided by $Z_0$, gives for the event in question the upper bound
$$
 \exp(CV\beta^{-1/40})\,\eta^{-r/2}(h/\eta)^{k/2}.                 \tag{3}
$$
The corresponding bounds under normalized vacuum probability omit the factor $\eta^{-r/2}$ and use $K_h>k$. For massive vacuum probability, uniformly for $0\le m\le M/N$ at fixed $M$, replace $h$ in the factor $(h/\eta)^{k/2}$ by $\sqrt{h^2+m^2}$ and multiply by $\exp(3Vm^2/\eta^2)$. This follows from the exact massive spectral product on the $k$ counted modes and $\log(1+y)\le y$ on their complement. Its denominator satisfies $Z_m\ge Z_0$.

For any fixed $\kappa>0$ choose $k=C_{\alpha,\kappa} V\beta^{-1/40}/\log N$. Then $\log(\eta/\sqrt{h^2+m^2})\ge(\alpha/2)\log N$ for large $N$, and (3) and both massive and massless vacuum bounds are at most $e^{-\kappa V\beta^{-1/40}}$. This proves, in particular,
$$
 \sup_{0\le m\le M/N}\frac{\langle K_h\rangle_m}{12V}
 \le C_{\alpha,M}\frac{\beta^{-1/40}}{\log N}.                      \tag{4}
$$
For mean counts one uses $K_h\le12V$ on the exceptional event. For the terminal law the same operation costs its fixed rank $r$ and $Z_0/Z_{\rm top}\le 2^{r/2}$.

## The retained terminal integral

In the actual spectral ramp use physical threshold $bh/2$ and zero the filtered top integral on $K_h>r+k$. Write $R_N^{\rm kept}$ for this integral divided by the full $Z_0$, and $R_N=Z_{\rm top}/Z_0$. The [finite-rank filter comparison](running_physical_mode_count.md) and (3) give
$$
 |\log R_N^{\rm kept}-\log R_N|
 \le \frac r2\log(1+192N^{\alpha-1})
       +2^{1+r/2}e^{-\kappa V\beta^{-1/40}} .                       \tag{5}
$$
The rank on every kept field obeys (1). No fine vacuum factor is dropped in the retained integral. The exceptional fields have the same exponentially small absolute cost, times the fixed source constant, in every original bounded terminal word by the full raw-word domination. The same exclusion and the strength-uniform filter comparison of [the two-source criterion](running_two_source_ratio.md) apply on both positive insertions used in the test for a margin below four. A growing retained rank still allows a small number of modes to control this ratio.

## The uncapped first logarithmic moment

Under the vacuum retain all indices. Under the original top law retain $i>r$. Multiplication of the corresponding density by
$$
 \exp\!\left[\frac12\sum_{i\ {\rm retained}}
                   (\log(\eta/\sigma_i))_+\right]
$$
on its positive support cancels the factors below $\eta$ in the vacuum product or in the ordered upper bound for $T_b$. Here the positive part of a real number is its maximum with zero. The resulting numerator is bounded by the pure-gauge integral of the full capped product times $\eta^{-r/2}$ for the top law, and times one for the vacuum. Both denominators satisfy (1) of the relative pressure proof. Thus the expectation of this exponential under either law is at most $\exp(CV\beta^{-1/40})$. This includes arbitrarily small **positive** retained singular values; exact zeros among retained indices have zero probability under the respective law.

Jensen bounds the expected missing sum divided by $12V$ by $C\beta^{-1/40}$. Exponential Markov gives the same bound outside an event of probability at most $\exp(-c V\beta^{-1/40})$ for suitable constants. On the energy shell (4) of the relative pressure proof holds in both directions for the capped log sum by the same Lipschitz comparison. The number of omitted indices is at most $r$, costing $r|\log\eta|/(12V)$ for their capped sum. Outside the shell the capped log average is bounded by $|\log\eta|$ and the probability is exponentially small. For the free grid the capped logarithm differs from its continuum integral by at most $C/(\eta N)$ by Lipschitz continuity of the free singular symbol. Its continuum cutoff error is at most $C\eta^4$. It follows that the normalized empirical sum of $|\log\sigma_i|$ over retained indices converges **in mean absolute error** to
$$
 \frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}|\log\sqrt{A(k)}|\,d^4k
$$
with error at most $C\beta^{-1/40}$; the same error bound holds with the stated high probability. This reaches exponent one at the uncapped endpoint of [the earlier sublinear logarithmic-moment estimate](running_uncapped_logarithmic_spectrum.md). The inverse weights of the fixed number of potentially saturated terminal modes still require separate control.

Signed by OpenAI Codex.
