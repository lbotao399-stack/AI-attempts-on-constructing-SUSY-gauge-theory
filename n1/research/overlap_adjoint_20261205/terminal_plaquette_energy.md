# Weak-coupling normalization and a plaquette-energy criterion for the terminal source

Issue #305, adjoint overlap C14. Li Botao (operator), OpenAI Codex (calculation). On the fixed-resolution sequence $N=32b$, $b=3^j$, $j\ge1$, keep $r=12\cdot32^4$ original terminal coordinates. Let $R_N(\beta)$ be the gauge integral of their full top-word coefficient divided by the original massless vacuum. The [source criterion](terminal_normalization_equivalence.md) proves that a uniform upper bound for this positive number bounds all normalized terminal coefficients at this resolution. Its top-word density $T_b$ includes sectors with zero vacuum density.

At a central flat orbit the full fine operator $D$ is the free thermal overlap, up to a gauge change. With the original averaging coisometry $Q_b$ the terminal inverse there is
$$
 D_b^{-1}=c_b1+b^{-1}Q_b D^{-1}Q_b^T,\qquad c_b=(1-b^{-1})/2.
$$
The [free thermal bound](free_anchor.md) gives $\|D^{-1}\|\le2/\sin(\pi/N)$. Since $\sin(\pi/N)\ge2/N$, $\|D_b^{-1}\|\le65/2$ there, uniformly across $N=32b$. Conversely the Hermitian part of $D_b^{-1}$ is $[(1+b^{-1})/2]1$ by the massless Ginsparg–Wilson identity. A central orbit therefore gives
$$
 2^{-r/2}\le[\operatorname{Pf}(CD_b)]^{-1}\le(65/2)^{r/2}.
$$
The lower bound follows also from $\|D_b\|\le2$ and the fixed Pfaffian orientation. The top-word numerator and vacuum are integrals of bounded continuous gauge-invariant amplitudes times $e^{-S_W/g^2}$, after removal of the same $e^{6\beta N^4}$. The full collar is part of each amplitude. At every central orbit each is strictly positive, and their ratio is $[\operatorname{Pf}(CD_b)]^{-1}$ by the exact terminal identity. Central holonomies differing by a flat center change act identically on adjoint shifts and the block averaging; hence all sixteen give the same ratio. The [central logarithmic residue](ward_mass_compact_residue.md) without any clovers, at fixed $N$, now yields
$$
 R_N(\infty):=\lim_{\beta\to\infty}R_N(\beta)
   =[\operatorname{Pf}(CD_b)|_{\rm central}]^{-1}.
$$
The same concentration under the probability weighted by the top word implies that the probability of $s_{\min}(D_b)\ge1/65$ tends to one at fixed $N$. Indeed the central lower singular bound is $2/65$ and $D_b$ is continuous on a neighborhood of each center where $T_b>0$. Its complement has vanishing normalized weight by central concentration.

For the actual family $\beta_N=4\log N/K_0$ with the common $K_0$ of the [regular Ward root](ward_mass_calibrated_domains.md), let $\langle\ \rangle_{\rm top,\beta}$ and $\langle\ \rangle_{\rm vac,\beta}$ denote integration with the full top-word and vacuum densities, each divided by its own positive integral. The scalar observable $S_W/4$ is the sum over plaquettes of $(2-\operatorname{Tr}U_p)/2$. Differentiating the two original integrals on a finite interval gives
$$
 \log R_N(\beta_N)=\log R_N(\infty)
 +\lim_{A\to\infty}\int_{\beta_N}^{A}
 \left(\langle S_W/4\rangle_{\rm top,\beta}
              -\langle S_W/4\rangle_{\rm vac,\beta}\right)d\beta .
$$
The improper signed integral exists at each cutoff by the proven positive finite endpoint. Thus the required uniform upper bound is equivalent to a uniform **one-sided bound on this signed integral**. The energy in either expectation includes all $6N^4$ plaquettes. Position-dependent contributions from the hierarchical averaging are retained. The formula requires no absolute-continuity division of the top measure by the massless vacuum. It is the continuous-parameter counterpart of the finite increment identity used by the [November mass-current comparison, `accumulate`, lines 68–82](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/MassiveCompletion/PCACReadout.lean#L68-L82).

For example, if the difference of the *averages over all plaquettes* of the two expected deficits is bounded above by $c\,\beta_N/(6N^4\beta^2)$ for all $\beta\ge\beta_N$, then $R_N(\beta_N)\le(65/2)^{r/2}e^c$. This is a sufficient estimate on the original two laws. Its validity on the running family is open.

The order of limits matters even for the fine gauge fields. For any fixed $M>0$, the event that every adjoint plaquette chord is below $M/N^2$ contains an open neighborhood of all central orbits on each finite lattice. Its probability under the top-word law tends to one as $\beta\to\infty$ at each fixed $N$. On the Ward family, $\beta_N/(N^2\log N)\to0$ and the [small-curvature probability bound](smooth_history_probability.md) gives a probability tending to zero with upper logarithmic rate $-9$ in units $N^4\log N$. Choose a comparison coupling for each $N$ so that the probability of this same event exceeds $1-1/N$. The total variation distance (supremum of event-probability differences) between these two positive top-word laws tends to one. This rules out a vanishing full-law total variation error in this ordered weak-coupling comparison. The signed energy test remains open and compares only the normalization required by the physical sources.
