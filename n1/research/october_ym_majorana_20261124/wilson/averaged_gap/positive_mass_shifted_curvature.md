# Spatial tests away from the middle of the long Ward arc

Wilson–Majorana B08.3.4, Li Botao and OpenAI Codex, from a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14. Use the two-step current at $0,t$ with $t=N/3$, $m=1/2592$, $M=\log(1+m)$ and $\beta=4\log N/K$ for fixed $K>0$. Insert a spatial gauge test at $2t+d$ with integer $d$. The original fine Wilson gauge and massive Pfaffian are integrated. The normalized one-sheet functional may now have a complex density. For $\ell=\lfloor\beta^p\rfloor$, $0<p<1/72$, and $|d|\le A\ell$ with any fixed $A$, the original two-spatial-clover mean still converges to the Maxwell mean with error at most $C_{m,A}\beta^{-1/24}(\log\beta)^C$, in units of each original positive current norm. The spatial paths have the length and diameter in [the midpoint theorem](positive_mass_midpoint_curvature.md).

**The two columns.** Use the same positive transfer $T$, two-step mark $T_v$ and complex unit source direction $v$ in a fixed spin projection $\sigma$. Put $a=t-2$, $b=N-t-2$. For each projected spin output set
$$
 W_d=T^{a/2+d}T_v T^{b/2-d}.
$$
A spatial multiplier $F$ between the unequal pieces of the long arc gives the ordered pairing of $W_d$ and $W_{-d}$ with $F$ on their right. More explicitly, with temporal origin chosen so the long arc starts after the sink, the two outer exponents next to $F$ are $b/2+d$ and $b/2-d$. One ordering gives $\operatorname{Tr}(F W_{-d}^*W_d)$ and the reflected offset interchanges $d,-d$. The middle transfer has power $a$ in both orders. Sum the traces over the projected spin outputs and divide by $N^3Z_N$, as in the [current dictionary](positive_mass_midpoint_curvature_review.md). At $F=1$ the result is $v^*G_\sigma(t)v$, independently of $d$; write $\mu_d$ for the resulting normalized functional on spatial gauge functions. The two diagonal column norms squared in these units are $v^*G_\sigma(t+2d)v$ and $v^*G_\sigma(t-2d)v$.

Let $\pi_+,\pi_-$ be the two positive gauge probabilities of the normalized columns $W_d,W_{-d}$ separately. They are the central cuts for separations $t+2d,t-2d$, whose long arc lengths are even. For any $F$, Hilbert–Schmidt Cauchy–Schwarz after multiplying both columns by $|F|^{1/2}$ gives
$$
 |\mu_d(F)|\ \le\
 \frac{\sqrt{(v^*G_\sigma(t+2d)v)(v^*G_\sigma(t-2d)v)}}{v^*G_\sigma(t)v}
 \left(\mathbb E_{\pi_+}|F|\,\mathbb E_{\pi_-}|F|\right)^{1/2}.
 \tag{1}
$$
The phase of $F$ is bounded by one even at zeros. This estimate also bounds total variation on any event by applying it to all tests dominated in modulus by its indicator.

**Loss in the shifted pairing.** The positive spectral measure at separation $t$ is the normalized measure on the transfer eigenvalue pairs in direction $v$. A shift $j$ multiplies it by $e^{-jE}$, where $E$ is the signed transfer energy. At either $u=t\pm2d$ the mass outside $|E-M|\le48/\ell$ is at most
$$
 C_mg^2e^{-Mu}\exp[-48(\lfloor N/7\rfloor-2)/\ell].
$$
Indeed the two comparison times $u\pm(\lfloor N/7\rfloor-2)$ stay disjoint and below $N/2$ for all sufficiently large $N$. Use the two-sheet upper bound on these times, just as in the [proved cutoff of the energy band](positive_mass_ribbon_window.md), and its [improved scale](positive_mass_curl_entropy.md). Relative to $e^{-M(u-t)}v^*G_\sigma(t)v$ this costs $O_m(e^{-cN/\ell})$ with $c>0$, since $48/7>(\log160)/3$. In particular both measures $\pi_\pm$ obey the same fieldwise density bound $\exp[C_{m,A}(N/\ell+\log N)]$ with respect to the vacuum slice. The [positive Gram floor](positive_mass_ribbon_window.md) holds for each $u$ by the same log-convex extrapolation.

For clarity write $R$ for the fraction preceding the square root of expectations in (1). It is at least one by Cauchy–Schwarz at $F=1$. In $R^2$ restrict both copies of the measure at $t$ to the band. The discarded terms cost $O_{m,A}(e^{-cN/\ell})$ by the just proved shifted bound, as the retained normalized exponential moments after removing $e^{\mp2dM}$ are bounded by $e^{96A}$. Interchanging the two retained energy variables averages the integrand to $\cosh(2d(E-E'))$. Consequently
$$
 1\le R^2\le\cosh(192|d|/\ell)+O_{m,A}(e^{-cN/\ell}).              \tag{2}
$$

When $d=o(\ell)$ this also gives a probability approximation for every bounded spatial test, independently of its range or Fourier content. Regard the columns as a single direct sum over spin and normalize each to unit Hilbert–Schmidt norm. Their inner product is real and equals $1/R$. The Hilbert–Schmidt distance of these normalized columns is therefore $\sqrt{2-2/R}$. Subtracting the diagonal probability $\pi_+$ from the normalized off-diagonal pairing in (1) gives a total variation norm at most $R\sqrt{2-2/R}+R-1$. Equation (2) bounds it by $C_m|d|/\ell+O_m(e^{-cN/(2\ell)})$ if $|d|/\ell\le1$. The total variation norm here is the supremum over complex tests of modulus at most one.

**Unclipped clovers.** Use spatial translation invariance of both summed ends to replace the scalar product of two rooted divided plaquettes by its spatial average. On the simultaneous good events of [the midpoint calculation](positive_mass_midpoint_curvature.md), this average differs from its full Maxwell mean by $C_m\beta^{-1/24}(\log\beta)^C$ pointwise. The exceptional probability under each $\pi_\pm$ is at most $\exp[-N^3\beta^{-1/12}+O_{m,A}(N/\ell+\log N)]$, by its vacuum bound and the density comparison. The test has magnitude at most $\beta$. Thus (1)–(2) give the stated uniform error for both temporal orderings and every original plane direction. In addition the same entropy argument as for [the magnetic divergence](positive_mass_magnetic_divergence.md) applies under each $\pi_\pm$. In (1) insert the squared magnitude of that divergence to obtain an absolute normalized bound $C_{m,K,A}/\beta^2$ throughout this window. The result concerns spatial gauge insertions away from the midpoint of the actual long arc. The endpoint spin ordering still compares marks at $0,t$.
