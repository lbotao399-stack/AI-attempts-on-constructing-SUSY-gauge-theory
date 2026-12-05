# Counting physical low modes by the Pfaffian factors

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, derivation. Use the $N=32b$ thermal family, $V=N^4$, $r=12\cdot32^4$, and $\beta=4\log N/K_0$. The complete terminal insertion at mass zero has a spectral truncation of rank at most $r+C V/\log N$ whose log normalization error tends to zero. The same count bounds the change of pressure per site between two strictly positive physical masses by $C/\log N$.

For $0<h<1$ let $K_h$ count the massless fine singular values $\sigma_i\le h$, with multiplicity. On every field the vacuum density satisfies $p\le h^{K_h/2}$. The full terminal density satisfies $T_b\le h^{(K_h-r)_+/2}$, where the positive part is $\max(0,K_h-r)$. Indeed the [finite-rank minimax estimate](running_uncapped_logarithmic_spectrum.md) bounds it by the product of the square roots of the singular values after the first $r$. At positive mass $m$ the exact spectral product gives the third pointwise estimate
$$
 \operatorname{Pf}(CD_m)\le(h^2+m^2)^{K_h/4}
 \qquad (h^2+m^2<1).
$$
Every other factor is bounded by one. The pure gauge upper bound divided by the vacuum lower bound is at most $e^{C V}(1+\beta)^6$. Therefore for every $k\ge0$,
$$
 \frac1{Z_0}\int_{\{K_h>r+k\}}dU\,\prod_\square W_\beta(U_\square)T_b(U)
 \le e^{C V}(1+\beta)^6 h^{k/2}.                                    \tag{1}
$$
This is an absolute estimate with the original massless normalization and covers all field sectors. For the probability of $\{K_h>k\}$ in the massive vacuum one similarly obtains $e^{CV}(1+\beta)^6(h^2+m^2)^{k/4}$ uniformly in $m$, since $Z_m\ge Z_0$. For the massless vacuum set $m=0$.

In particular fix $0<\alpha<1$ and take $h=N^{-\alpha}$. On the Ward family $\log(1+\beta)/V\to0$. For each fixed $\kappa>0$ choosing $k=C_{\alpha,\kappa}V/\log N$ in (1) gives a bound $e^{-\kappa V}$ for all sufficiently large periods. In the massive vacuum, uniformly for $0\le m\le M/N$ with $M$ fixed, $h^2+m^2\le2N^{-2\alpha}$ eventually. The same conclusion follows, with a possibly larger constant. Since $K_h\le12V$, this implies
$$
 \sup_{0\le m\le M/N}\frac{\langle K_h\rangle_m}{12V}
 \le\frac{C_{\alpha,M}}{\log N}.                                    \tag{2}
$$

For the terminal word, use the physical ramp with threshold $M_{\rm filter}=bh/2$. Its positive eigenvalues occur only for $\sigma_i<h$, so its rank is at most $K_h$. Restrict the filtered top integral, still divided by $Z_0$, to $K_h\le r+k$ and denote it by $R_N^{\rm kept}$. With $R_N=Z_{\rm top}/Z_0$, apply the [pointwise full Pfaffian filter](terminal_spectral_window.md) and (1), as in [the rank comparison](running_terminal_rank.md). This yields
$$
 |\log R_N-\log R_N^{\rm kept}|
 \le \frac r2\log(1+192N^{\alpha-1})+2^{1+r/2}e^{-\kappa V}.
                                                                    \tag{3}
$$
Indeed $3/M_{\rm filter}=6/(b h)=192N^{\alpha-1}$ and $R_N\ge2^{-r/2}$. For example $\alpha=1/2$ gives a square-root rate in $N$ at fixed $r$. The omission of the rank-exceptional configurations in each original terminal word also has exponentially small absolute error after division by $Z_0$, by the complete word domination.

For two fixed $0<M_1<M_2$ define $x_i=M_i^2/N^2$. By [the exact normalized mass derivative](running_physical_mass_response.md) the contribution from $\sigma_i>h$ to the integral of the derivative divided by $V$ is at most $3(x_2-x_1)h^{-2}$. Indeed $x+(1-x)\sigma_i^2\ge\sigma_i^2$. The complementary contribution is at most $3\sup_m(\langle K_h\rangle_m/(12V))\log(x_2/x_1)$ since the denominator is at least $x$. At $\alpha=1/2$ this gives
$$
 0\le\frac1V\log\frac{Z_{M_2/N}}{Z_{M_1/N}}
 \le \frac{3(M_2^2-M_1^2)}N+
       \frac{3 C_{1/2,M_2}}{\log N}\log\frac{M_2^2}{M_1^2}.        \tag{4}
$$
This estimate controls two positive masses after dividing the logarithm by the number of fine sites. At mass zero the exact positive remainder in (2) of the mass-response proof still needs a uniform physical estimate. Equation (3) still requires a bound on the retained massless ratio for C14.

Signed by OpenAI Codex.
