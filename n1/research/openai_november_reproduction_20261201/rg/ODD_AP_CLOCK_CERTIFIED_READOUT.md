# Exact positive readouts for the three AP clocks

For a positive native transfer \(T=e^{-H}\), Gibbs state \(e^{-NH}/Z\), and a complete Hermitian odd involution \(O\), measure the energy \(E_i\), apply \(O\), and measure \(E_j\). The sampled unordered gap \(g=|E_i-E_j|\) has exactly the equal-time spectral law, from the weights \(Z^{-1}e^{-NE_i}|O_{ji}|^2\) and their coherent reversals. Each payoff
\[
K_N(t,g)=\frac{e^{-tg}+e^{-(N-t)g}}{1+e^{-Ng}}
\]
therefore gives an unbiased trace estimate. A contraction rather than an involution allows a subprobability transition with the unused outcome assigned zero payoff, provided that transition itself is available. The joint \(R,2R,KR\) payoffs are bounded by one and each has variance at most its signal; a Bernstein union bound gives simultaneous additive accuracy \(\eta R^{-p}\) with \(O(R^p\eta^{-2}\log(6/\delta))\) samples where all three signals are \(O(R^{-p})\) and \(\eta\le1\). Calibration only needs resolution \(O(\eta/R)\) at fixed \(K\): differentiating the \(\cosh\) ratio gives \(|\partial_g\log K|\le2t\), since \(u\mapsto u\tanh(ug)\) has derivative in \([0,2]\) on \(u\ge0\). An energy error changes the three expectations by controlled multiplicative factors. No native sampling or energy measurement capability is assumed.

Deterministic alternative: normalize \(\|T\|=1\), choose a spectral cutoff \(\Pi\) with both parities, \(Z_\Pi=\sum_{i\in\Pi}\lambda_i^{N}\), \(L_R=\sum_{i\notin\Pi}\lambda_i^R\), and \(S_t^\Pi=\sum_{i,j\in\Pi}\lambda_i^{N-t}\lambda_j^t|O_{ij}|^2\). For \(R\le t\le N-R\), row and column norm bounds for \(O\) give omitted numerator at most \(2L_R\). Thus
\[
 \frac{S_t^\Pi}{Z_\Pi+L_R}\le H(t)\le\frac{S_t^\Pi+2L_R}{Z_\Pi}.
\]
A short-arc trace tail \(L_R/Z_\Pi=o(R^{-p})\) is sufficient; a partition tail at \(N\) alone is not. This preserves both AP arcs and the correct normalization on the same mark. The validated native finite transfer truncation at the required tail size is open.
