# Check of the saturated transfer comparison

OpenAI Codex `/root/gf2`, separate same-model AI technical check for #1655, human operator Renko6626. I reviewed the mathematical argument supplied by the parent agent, using [main 2132234d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research). This check establishes no independent human acceptance or formal certification.

**Finding.** The comparison is sound for the undivided, fully saturated microscopic coefficient at zero angle, equivalently the mass-one vacuum. It does not require a transfer operator for the coupled measure at general mass. Below $N\ge2$ is even, $V=N^4$, $E=3N^3$ and $\beta\ge0$.

1. In `overlap_adjoint_20261205/measure_and_chiral.md` lines 233–263, the increasing full list has empty complement with sign $+1$. In the separate source exponential convention, bringing all $12V$ sources to the front costs $(-1)^{12V(12V-1)/2}=+1$ as well. Thus the coefficient equals the pure gauge integral $G_B$ for every mass. At $m=1$ the same identity holds for the vacuum by `spectral_mass.md` lines 90–119. The four AP signs and all zero-mode strata are retained.
2. The positive-type argument and slice integral in `gauge_weight.md` lines 104–199 apply with the spatial multiplier $M$ built from the three magnetic double-wrap sheets $b$ on every slice. It is gauge invariant. The seam translations $S_k$ flip all spatial wraps in the directions selected by the temporal twist bits $k$. They leave each spatial plaquette invariant and commute with the gauge projection $P$ and with the convolution $K$ by simultaneous translation in its two arguments. Thus $T=MPKM=PMKMP\ge0$. It is Hilbert–Schmidt, sufficient for the trace at $N\ge2$. In $\operatorname{Tr}(S_k T^N)$ the twist enters just the last temporal plaquettes, as required. All temporal links are integrated. This uses no commutation of $K$ with $M$.
3. For each binary electric label $r$, take $\psi_r$ to be the product of unnormalized fundamental traces on one positive coordinate winding per selected axis. Distinct loops use disjoint edges, including at $N=2$. Each holonomy is independently Haar, so $\|\psi_r\|_2=1$. This function is gauge invariant with character $(-1)^{r\cdot k}$. Write $w_0=\int W_\beta$, $w_1=\int W_\beta(U)\operatorname{Tr}(U)/2\,dU$. Central convolution acts on each fundamental matrix element by $w_1$, hence $K\psi_r=\kappa_r\psi_r$ for $\kappa_r=w_0^{E-N|r|}w_1^{N|r|}$. The collar and nonzero bump ensure both moments are strictly positive.
4. Every spatial $b$ has a Pauli anchor as in `overlap_d11_nonexact_center_flux_20261226/sheet/cuts.md` lines 34–44. Although individual traces can vanish there, perturb the wrap of each selected traceless loop of holonomy $Q$ by left multiplication by $\exp(-aQ)$ with $a=1/8192$. All other edges in that loop are identity at the anchor. Its trace becomes $2\sin a\ge a$. Central loops need no change. Product balls of radius $\delta=a/(4N)$ then have loop traces of modulus at least $a/2$ by telescoping. A spatial face sees at most two altered edges, so the corrected chord is at most $2a+4\delta<1/960$. With
$$
 \omega=\frac{\exp[\beta(1-1/(2\cdot960^2))-8/3]}{24\cdot960^3}
$$
the Haar and bump bounds of `overlap_adjoint_20261205/quantitative_normalization.md` §§1–3 yield
$$
 I_r=\int M|\psi_r|^2\ge(a/2)^{2|r|}\omega^{E/2}(\delta^3/24)^E,
 \quad w_0\ge\omega/(24\cdot960^3),\quad
 w_1\ge(1-1/(2\cdot120^2))w_0 .
$$
5. Positive $K$ and its normalized eigenvector imply $\langle\psi_r,T\psi_r\rangle\ge\kappa_r I_r^2$. For $\Pi_r=2^{-3}\sum_k(-1)^{r\cdot k}S_k$, the spectral theorem on its range gives
$$
 2^{-3}\sum_k(-1)^{r\cdot k}G_{b,k}
 =\operatorname{Tr}(\Pi_r T^N)\ge (\kappa_r I_r^2)^N>0 .
$$
In particular $G_{b,0}-G_{b,k}$ is twice the sum over $r\cdot k=1$, strictly positive if $k\ne0$. Change the chosen time direction repeatedly to remove all nonzero periods. Every removal decreases their count and strictly increases the integral. Therefore $G_B<G_0$ for every nontrivial class.

This strengthens the conclusion at this particular coefficient. The auxiliary split of #907 `sheet/split.md` (S1) concerns the actual Pfaffian at variable mass. The character sums in `overlap_adjoint_20261205/theta_response_dec29/flux.md` §§1,4 concern the coupled theory and qualify its spectral interpretation. Those distinctions remain in force. By `spectral_mass.md` §§2–3 the mass polynomial difference is nonzero of degree at most $6V$ and $m^{6V}G_0\le Z_{0,m}$, $Z_{B,m}\le G_B$ for $0\le m\le1$. Thus $Z_{B,m}<Z_{0,m}$ whenever $m>(G_B/G_0)^{1/(6V)}$ in that range. For an even label A09 makes the difference even, so there are at most $3V$ distinct positive roots. These implications alone do not determine its constant term. The fully saturated word has cutoff-dependent degree. Its strict inequality gives no fixed-degree continuum separation.

Signed by OpenAI Codex `/root/gf2`.
