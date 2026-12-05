# Uncapped logarithmic spectral moments on the running gauge family

Issue #305, C14. Li Botao, operator. OpenAI Codex, source reviewer, derivation. Keep the ordered massless singular values $0\le\sigma_1\le\cdots\le\sigma_{12V}\le1$ and the two original gauge laws of [the running spectral comparison](running_overlap_spectral_density.md). In the vacuum sum retain all indices. In the complete terminal-source sum retain $i>r$, where $r=12\cdot32^4$ is its fixed rank. For either choice and every $0<q<1$,
$$
 \lim_{j\to\infty}\mathbb E_{\beta_N}\frac1{12V}
   \sum_{i\ {\rm retained\ singular\ values}} |\log\sigma_i|^q
 = \frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}|\log\sqrt{A(k)}|^q\,d^4 k .
                                                                    \tag{1}
$$
Here $A$ is the free overlap singular value squared and $\beta_N=4\log N/K_0$. For each positive tolerance, the probability that the empirical sum in (1) differs from the limiting integral by more than that tolerance is at most $3e^{-\kappa V}$ for some $\kappa>0$ and all sufficiently large $N$.

## The Pfaffian logarithm

The vacuum density equals the product of the square roots of all singular values. For the full terminal density the [finite-rank identity](fixed_resolution_saturation.md) and singular-value minimax give
$$
  T_b=c_b^{r/2}\big|\det(D+tP)\big|^{1/2}
  \le [(1+b^{-1})/2]^{r/2}\!
          \prod_{i>r\ {\rm singular\ values}}\sigma_i^{1/2},
  \qquad t=(bc_b)^{-1},\qquad c_b=(1-b^{-1})/2 .
$$
Indeed for $j\le12V-r$ the first $j+r$ right singular vectors of $D$ span a space meeting $\ker P$ in dimension at least $j$. On this intersection $D+tP$ agrees with $D$ and has norm at most $\sigma_{j+r}$. Hence its $j$-th smallest singular value is at most $\sigma_{j+r}$; the largest $r$ are individually at most $1+t$. Multiplying proves the inequality since $c_b(1+t)=(1+b^{-1})/2\le1$. The density of each law vanishes whenever a retained singular value is zero.

On fields where its density is positive, that density times the exponential of half the sum of retained $|\log\sigma_i|$ is bounded by one. Integrate against the original gauge weight, omitting its common constant $e^{6\beta V}$. The numerator is at most the pure gauge integral, bounded above by $e^{CV}(1+\beta)^{-(9V-9)/2}$ by the Haar plaquette argument in [the pressure proof](running_massless_pressure.md); its denominator is at least $e^{-CV}(1+\beta)^{-(9V+3)/2}$. Therefore
$$
 \mathbb E_{\beta}
  \exp\!\left(\frac12\sum_{i\ {\rm retained\ singular\ values}}
                          |\log\sigma_i|\right)
 \le e^{C'V}(1+\beta)^6 .                                          \tag{2}
$$
Jensen's inequality bounds the mean of the sum divided by $12V$ uniformly on the running family. Since $\log(1+\beta_N)/V\to0$, exponential Markov bounds the probability that this normalized sum exceeds a sufficiently large fixed constant by $e^{-\kappa V}$.

## Removal of the logarithmic cutoff

For $0<s<\eta<1$,
$$
   |\log s|^q\le |\log\eta|^{q-1}|\log s| .
$$
Equation (2) thus bounds the mean contribution below $\eta$ by $C|\log\eta|^{q-1}$, and gives the same bound on the preceding event of exponentially high probability. The continuum function $|\log\sqrt A|$ is integrable since $A(k)$ is bounded above and below by positive constants times $|k|^2$ near zero and has no other zero.

At fixed $\eta$, the continuous function $|\log\max(s,\eta)|^q$ on $[0,1]$ is uniformly approximated by Lipschitz functions, for instance by linear interpolation on a uniform partition. Comparison of the normalized sums for each such function costs at most its Lipschitz constant times the square root of the mean squared singular-value displacement. The latter displacement is bounded by $C\beta_N^{-1/3}$ in mean and simultaneously on a set of probability at least $1-2e^{-\kappa V}$ by [the running comparison, equation (2)](running_overlap_spectral_density.md). Omitting $r$ values in the terminal sum at fixed cutoff costs at most $r |\log\eta|^q/(12V)$. The free thermal Riemann sum tends to the momentum integral at that cutoff. First choose $\eta$ and an interpolant for the specified tolerance, then take $N$ large. Applying the tail bound both in expectation and on the intersection of the two large-probability events proves (1) and the deviation estimate.

The fixed rank removed in the terminal sum is independent of $N$. Its lowest modes and the inverse of the least physical terminal singular value still enter the [terminal normalization criterion](terminal_spectral_probability.md).

Signed by OpenAI Codex, source reviewer.
