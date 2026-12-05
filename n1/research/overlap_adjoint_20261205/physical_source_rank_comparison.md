# The terminal normalization with a plaquette-dependent rank bound

Issue #305, C14/C18. Li Botao (operator), OpenAI Codex (derivation). Use the [terminal normalization and spectral ramp](running_terminal_rank.md) merged in [PR #332](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/332) at `dc54a6364401c8562a839fb2bea20753bf1f3d07`. Write $R_N=Z_{\rm top}/Z_0$ for the original complete terminal top word divided by the original massless vacuum, $r$ for its fixed terminal rank, $b=N/32$, $V=N^4$, and $\beta=\beta_N$ for the Ward coupling. The same scalar reduction can use at most $C V/\beta$ fine modes and still approximate $\log R_N$ with vanishing absolute error. This improves the earlier bound $C V\beta^{-2/9}$.

Indeed take $M=b/(2\beta^{1/4})$ in the original ramp $h(b|D|)$: it equals one below $M$, decreases linearly to zero at $2M$, and vanishes above that threshold in the variable $b|D|$. All contributing fine singular values are at most $\beta^{-1/4}$. At this cutoff [the local plaquette count](plaquette_low_mode_count.md) gives on the original two-sided action shell, for a constant $C$ independent of $N$,
$$
 \operatorname{rank}h(b|D|)\le
 3072\sum_{\substack{x\\\mathrm{sites}}}
     (14\beta^{-1/2}+N^{-2}+W(x))^2\le C V/\beta.                     \tag{1}
$$
Here $W(x)$ is the local plaquette chord bound of that proof. Its squared sum is bounded by a constant times $V/\beta$ on the shell; $N^{-4}\le1/\beta$ eventually.

Let $R_N^{\rm kept}$ use exactly the positive filtered top density of PR #332 on the event in (1), including all exact zero modes, and zero outside it. Divide by the same full $Z_0$. The original unfiltered top integral on the discarded set in units of $Z_0$ is at most $2e^{-2V}$ since the set misses the shell, the top density is at most one, and [the action-tail proof](massless_source_action_range.md) bounds the discarded bare gauge integral in these units. Its restriction may also exclude the [positive-density smooth-face neighborhoods](flat_face_source_tail.md), with an additional exponentially small absolute error. With only the rank restriction, the pointwise comparison of the two top densities and $R_N\ge2^{-r/2}$ yield
$$
 |\log R_N^{\rm kept}-\log R_N|
 \le\frac r2\log(1+6\beta^{1/4}/b)+2^{2+r/2}e^{-2V}.                 \tag{2}
$$
Indeed the filtered ratio is between $e^{-\delta}(R_N-2e^{-2V})$ and $e^\delta R_N$ with $\delta=(r/2)\log(1+3/M)$. Apply $-\log(1-y)\le2y$ for $y=2e^{-2V}/R_N\le1/2$ eventually. The full fine $D$ remains in the undivided Pfaffian, with only the physical insertion filtered. The [folded flux construction](physical_low_mode_multiplicity.md) puts order $V/\beta$ modes in the flat part of the ramp on open sets of strictly positive vacuum probability. Its source-integral estimate also shows why sharpness on support is different from sharpness after integration.

### Inverse moments at shrinking spectral thresholds

For $0<q<4$ and any $\tau_N\downarrow0$ with $\beta_N\tau_N^q\to\infty$, the massive, massless and separately normalized top-word laws all satisfy
$$
 \lim_{N\to\infty}
 \mathbb E\frac1{12V}\sum_{\substack{i=1,\ldots,12V\\\mathrm{singular\ values}}}
    \max(\sigma_i(D),\tau_N)^{-q}
 = \int_{[-\pi,\pi]^4}\sigma(p)^{-q}\,\frac{d^4p}{(2\pi)^4}.          \tag{3}
$$
The massive law may be taken at any $0\le m_N\le1$, with the spectrum on the left always that of the original massless $D$ sampled under that law. The normalized count below $x$ on the shell is at most $C(x^4+N^{-4}+\beta^{-1})$ by the local count. For $0<\tau_N<\eta$, the difference between the traces cut at $\tau_N$ and $\eta$ is bounded there by
$$
 C q\int_{\tau_N}^\eta (x^4+N^{-4}+\beta^{-1})x^{-q-1}dx
 \le\frac{Cq}{4-q}\eta^{4-q}+C(N^{-4}+\beta^{-1})\tau_N^{-q}.
$$
The discarded shell probability costs at most $2^{1+r/2}e^{-2V}\tau_N^{-q}$ for the top law and $2e^{-2V}\tau_N^{-q}$ for either vacuum. At fixed $\eta$ the truncated function is Lipschitz, so [the bulk spectral comparison](bulk_spectral_limit.md) supplies its free limit. The free count below $x$ is at most $\pi^2x^4/32$ for small $x$. Letting $\eta\downarrow0$ proves (3). In particular $\tau_N=\beta^{-1/4}$ works for every $0<q<4$. The physical inverse threshold $M/N$ for fixed $M$ does not satisfy the hypothesis. Equations (1)–(3) leave the uniform upper bound on $R_N^{\rm kept}$ open.
