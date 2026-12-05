# Absolute source weight of positive-density smooth-face regions

Issue #305, C14, same thermal Ward sequence. Li Botao (operator), OpenAI Codex (derivation). The [flux and Weyl examples](in_range_thermal_zero_modes.md) have rescaled mean action between one and two, but entire planes of plaquettes are physically smooth. The following estimate removes neighborhoods with this property from every fixed-degree **original** source integral. It also applies to inhomogeneous configurations.

Fix one lattice plane orientation and $M>0$, and let $J$ count its plaquettes with adjoint chord at most $M/N^2$. Put $V=N^4$. For any fixed $0<\eta\le1$ and any even degree $k$ terminal word $I_k$ in rows of norm at most one,
$$
 \limsup_{N\to\infty}
 \frac1{V\log N}\log\left[
 \frac1{Z_0}\int_{J\ge\eta V}dU_{\rm links}\,\prod_p W_\beta(U_p)\,|I_k(U)|
 \right]\le-6\eta .                                                    \tag{1}
$$
The logarithm of zero has value minus infinity. There also exists a fixed $d>0$ such that $J\ge dV/\log N$ costs at most $(1+1/\sqrt2)^k e^{-2V}$ after the same normalization, for sufficiently large $N$. Both estimates use $\beta$ on the logarithmic Ward family, and also hold on the regular one-loop calibration at the common terminal periods. A bounded gauge spectator of norm at most one is allowed.

### Independent plaquettes before restoring the original weight

Orient the spatial or temporal sweep along one axis of the chosen plane. Omit the last layer and retain the three face orientations containing the sweep axis. This gives $q=3(V-N^3)$ plaquettes. Conditional on the links along the sweep and the transverse links at the first slice, each successive slice of transverse Haar links is mapped bijectively onto the three sets of new plaquette variables by left and right translations and possible inversion. The change is triangular across slices and preserves product Haar. This concerns the periodic gauge variables; the gluino keeps its thermal spin structure independently of which gauge sweep is used. In the comparison measure tilt only these $q$ independent face variables by their shifted Wilson weights $e^{-\beta(1-\cos\theta)}$, where $e^{\pm i\theta}$ are the two fundamental eigenvalues of the face. After normalization they remain independent, and all remaining Haar variables are retained.

Write $z(\beta)$ for the one-face integral of this tilt, and $\widehat Z_0=e^{-6\beta V}Z_0$. The upper argument in [the vacuum pressure proof](massless_vacuum_pressure.md) gives $z(\beta)\le12(1+\beta)^{-3/2}$. In particular
$$
 \frac{z(\beta)^q}{\widehat Z_0}\le e^{AV}                              \tag{2}
$$
with the same $A$ as in [the source action range](massless_source_action_range.md): its proof of (2) there at unit coupling ratio uses exactly this upper bound on the retained faces and the tree-ball lower bound on $\widehat Z_0$. The original shifted weight differs from this unnormalized comparison by collar factors and omitted shifted Wilson factors, each at most one. The ordered Pfaffian bound supplies $|I_k|\le(1+1/\sqrt2)^k$. Hence the absolute original integral of an event divided by $Z_0$ is at most $(1+1/\sqrt2)^k e^{AV}$ times its probability under this independent-face comparison.

For $|\theta|\le (1+\beta)^{-1/2}$ the tilt is at least $e^{-1/2}$ and $\sin\theta\ge 2\theta/\pi$ for $\theta\in[0,1]$. Normalized Haar density $(2/\pi)\sin^2\theta\,d\theta$ gives
$$
 z(\beta)\ge\frac{8e^{-1/2}}{3\pi^3}(1+\beta)^{-3/2}.
$$
The adjoint chord is $2\sin\theta$. The [exact Haar chord bound](smooth_history_probability.md) gives Haar probability at most $(M/N^2)^3$ for large $N$, including both fundamental centre lifts. The one-face tilted success probability is thus bounded by
$$
 p_N=\frac{3\pi^3e^{1/2}}8(1+\beta)^{3/2}(M/N^2)^3.
$$
In the selected orientation there are $V-N^3$ independent trials. At most $N^3$ plaquettes of that orientation belong to the omitted layer. If $J\ge j>N^3$, at least $\lceil j-N^3\rceil$ independent trials must succeed. A union bound over subsets costs at most $2^V p_N^{\lceil j-N^3\rceil}$ for $p_N\le1$. Since $\log p_N/\log N\to-6$, (2) proves (1). For $j=dV/\log N$ the upper exponential rate in units of $V$ is $A+\log2-6d$. Taking $d=(A+\log2+3)/6$ proves the second claim.

Under the original massless vacuum, a specified plaquette in this plane is small with probability at most $d/\log N+e^{-2V}$ eventually, by translation invariance and the bound on $\mathbb E_0[J/V]$. The same reasoning applies to the positive massive vacuum uniformly for $0\le m\le1$, since its Pfaffian is at most one and $Z_m\ge Z_0$. For the separately normalized full top-word law one obtains the bound for a uniformly chosen plaquette, using $T_b\le1$ and $\int T_b\,d\mu_\beta\ge2^{-r/2}Z_0$ at fixed terminal rank $r$. Translation invariance by one fine link is unnecessary for that conclusion.

For the explicit open index-eight example centered on the modulated $12,34$ flux, every $13$ face is flat at the central field. Requiring even a fixed positive fraction of those faces to stay within $M/N^2$ has the cost (1), despite the mean action lying in the retained interval. This bounds that specified neighborhood and every other field satisfying the same geometric condition. The top-word contribution from the full index-eight sector with rough $13$ faces is still undetermined.
