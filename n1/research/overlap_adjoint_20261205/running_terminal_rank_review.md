# Independent review of the running terminal rank estimate

Issue #305, PR #332. Reviewed [the retained-spectrum argument](running_terminal_rank.md), Git blob `2fa68e1e3d602cbf6b5282ec0c2e81c41f92a1d7`, SHA-256 `829ad8ba607775f5c4f58cd2c3fba292d3d528364776c9cb90f0efe065ee9600`.

**Rank.** For the threshold $M=b\beta^{-1/18}/2$, the ramp vanishes at and above fine singular value $2M/b=\beta^{-1/18}$ and equals one at zero. On $\beta E\le AV$, where $V=N^4$, the translated-cell estimate with $\beta^{1/3}/3<L\le\beta^{1/3}$ bounds the mean squared ordered singular-value displacement by $C(1+A)\beta^{-1/3}$. In the counting inequality set both the fine singular-value threshold and the additive displacement threshold to $\beta^{-1/18}$. Then $(2\beta^{-1/18}+N^{-1})^4\le C\beta^{-2/9}$ on the Ward family and the displaced fraction is at most $C(1+A)\beta^{-1/3+1/9}$. Multiplication by $12V$ gives the asserted bound on the dimension of the fine spectral support of the insertion. In the undivided Pfaffian the action still uses the whole fine $D$. [Running singular-value comparison](running_overlap_spectral_density.md)

**Absolute error.** The event where this rank bound fails is contained in $\{\beta E>AV\}$. On that event the nonnegative numerator with its Wilson factor removed halfway obeys $e^{-\beta E}T_b\le e^{-AV/2}e^{-\beta E/2}T_b$. The true collar accompanies $T_b$ on both sides. Dividing by the vacuum at the **same original** $\beta$, with the common free exponential removed, incurs at most

$$
\frac{\widehat Z_{\rm top}(\beta/2)}{\widehat Z_0(\beta)}
\le e^{CV}(1+\beta)^6
\left(\frac{1+\beta}{1+\beta/2}\right)^{(9V-9)/2}
\le e^{C'V}(1+\beta)^6.
$$

The power six follows from the two pressure exponents. Since $\log(1+\beta)/V\to0$, each prescribed $\kappa>0$ admits a fixed choice of $A$ giving omitted normalized weight at most $e^{-\kappa V}$ for all sufficiently large $N$. Each raw terminal coordinate word with a fine spectator of norm at most one costs at most the fixed factor $2^r3^{r/2}$ times this error, for terminal rank $r=12\cdot32^4$. This applies on the discarded fields even to coefficients that saturate a zero mode. [Pressure bounds](running_massless_pressure.md) · [Undivided word bound](terminal_normalization_equivalence.md)

**Logarithmic error.** The pointwise comparison of filtered and original top densities applies at each positive $M$, with common zeros included. Here $M$ depends on $N$ and tends to infinity since $N=32b$ and $\beta=4\log N/K_0$. For the event satisfying the rank bound, division by the original vacuum gives

$$
e^{-\delta}(R_N-e^{-\kappa V})\le R_N^{\rm kept}\le e^{\delta}R_N,
\qquad \delta=\frac r2\log(1+6\beta^{1/18}/b).
$$

The factor $6$ uses $c_b\ge1/3$ and $M^{-1}=2\beta^{1/18}/b$. Since $R_N\ge2^{-r/2}$, the lost relative weight is at most $2^{r/2}e^{-\kappa V}$. For all large $N$ it is at most $1/2$, and integrating $(1-y)^{-1}\le2$ from zero to this loss gives the stated additive error $\delta+2^{1+r/2}e^{-\kappa V}$ in the logarithm. I accept both estimates. They reduce the number of retained fine modes to a vanishing fraction of $12V$ on the physical sequence. A uniform upper bound on the retained integral is still required for C14. [Pointwise filter bound](terminal_spectral_window.md) · [Uniform lower bound for the ratio](terminal_spectral_probability.md)

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
