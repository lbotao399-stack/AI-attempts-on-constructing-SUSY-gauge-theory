# Independent review of the static spatial plaquette susceptibility

Reviewed by a separate OpenAI Codex research agent. Here $N$ is the cubic lattice side in sites at fixed physical period, and $m_N\to0$ may have either sign. On one slice let $q_p=\operatorname{tr}_{\mathbf2}(U_p)/2$ and let $X$ be a finite real linear combination of $1-q_p$ at fixed spatial offsets. The perturbation adds $hX$ to the action on each time slice. In particular the single-plaquette stiffness is $\beta+h$ in the normalized fundamental trace convention. [October coupling and side](selected_lattice_curvature.md)

**Finite transfer.** Eventually $|m_N|\le1/2592$. On the gauge-invariant Hilbert space the positive transfer is $T=(vF_{m_N})^{1/2}K(vF_{m_N})^{1/2}$, where $K$ is the positive Wilson kinetic convolution and $vF_{m_N}$ is the product of spatial Wilson and Fock multipliers. The scalar multiplication $X$ commutes with $vF_{m_N}$. Consequently the physical insertions give

$$
Z_{m_N}(h)=\operatorname{Tr}\!\left[(e^{-hX/2}T e^{-hX/2})^N\right]
           =\operatorname{Tr}\!\left[(e^{-hX}T)^N\right].
$$

The hopping normalization cancels against the canonical Fock normalization in the original oriented partition. The antiperiodic time seam gives the ordinary thermal trace. Put $X_c=X-\operatorname{Tr}(XT^N)/Z_{m_N}(0)$. Differentiation inserts two marks at the same slice or at distinct slices. Cyclicity gives $N$ copies of each time separation, with the same-slice insertion $X^2$ counted once per slice. Thus

$$
\frac1N\left.\partial_h^2\log Z_{m_N}(h)\right|_{h=0}
=\sum_{\substack{0\le r<N\\\mathrm{time\ separations}}}
  \frac{\|T^{r/2}X_cT^{(N-r)/2}\|_{\rm HS}^{\,2}}{Z_{m_N}(0)}
\ge\frac{\operatorname{Tr}(T^N X_c^2)}{Z_{m_N}(0)}
=\operatorname{Var}_{\rm slice}(X).
$$

Here $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm. The right side is the variance in the positive one-slice marginal. [Canonical transfer normalization](wilson_majorana_transfer_compression.md) · [Positive slice law](../wilson/signed_window/physical_running_pressure.md)

**Maxwell input at the funded sides.** The actual $\beta/\log N$ tends to $11/(3\pi^2)$. With $b=\lceil(\log\beta)^2\rceil$, eventually $N\ge2b$, $(\log b+\log\beta)/b\to0$, $b^{21}/\sqrt{\beta}\to0$, and $b^8\log\beta/\sqrt{\beta}\to0$. These control the boundary clamps, Gaussian Taylor errors and scaled fixed-path replacements in the open-box proof. The positive-mass integration theorem requires $\beta\to\infty$ and $N\ge2b$. The bounded one-slice source used to prove the Maxwell law retains the bound $2|t|N^4$ on the additional log cost when stiffnesses are halved at fixed tilt $t$ and fixed source scaling. Transfer mass comparison by congruence applies to that same multiplier. Thus the one-slice Maxwell proof applies along the funded sequence. [Pure box estimates](../wilson/signed_window/pure_su2_pressure_ratio.md) · [Positive-mass pressure input](../wilson/signed_window/physical_pfaffian_mass_pressure.md) · [Signed one-slice Maxwell proof](../wilson/signed_window/signed_spatial_curvature_law.md)

For every marked plaquette the signed spatial mean bound is $0\le\langle1-q_p\rangle\le C[1+(N^{-1}+N^{-4})\log\beta]/\beta$. Hence $q_p\to1$ in probability, simultaneously for the finite family. The quaternion identity gives $\beta(1-q_p)=|\sqrt\beta\,v_p|^2/(1+q_p)$ on $q_p>-1$, where $v_p$ is the imaginary quaternion vector transported to the common root. Jointly the scaled defects converge in law to $|Y_p|^2/2$, where the three Maxwell colors are independent and each has lattice curl covariance $\Pi_{pq}$. [Spatial mean estimate](../wilson/signed_window/physical_running_pressure.md)

For the real coefficients $c_p$ in $X$, take independent copies of its positive slice law. Their scaled difference converges in distribution. Portmanteau for the nonnegative continuous squared difference gives

$$
\liminf\beta^2\operatorname{Var}_{\rm slice}(X)
\ge \operatorname{Var}\!\left(\sum_{\substack{p\\\mathrm{marked\ plaquettes}}}
                  c_p |Y_p|^2/2\right)
=\frac32\sum_{\substack{p,q\\\mathrm{marked\ plaquettes}}} c_pc_q\Pi_{pq}^{\,2}.
$$

The variance is one half of the mean squared independent-copy difference. For one color the covariance of squared centered Gaussians is $2\Pi_{pq}^2$. Each of the three independent colors contributes the same factor $1/4$ from the two trace defects. For a single plaquette $\Pi_{pp}=1/2$, giving the lower bound $3/8$. This proves a lower limit for the additive static susceptibility at finite lattice offsets on the specified sequence. Equality would require control of the other time separations and the upper second-moment tail.

**Lower bound for every spatial profile.** Combine any repeated faces into their coefficient on the positive plaquette. For a spatial face $p$ in the $i,j$ plane define $s_\alpha=|e^{ik_\alpha}-1|^2$ at lattice momentum $k$, and $S$ as the sum of the four $s_\alpha$. Write $d\omega=d^4k/(2\pi)^4$ on $[-\pi,\pi]^4$. Parseval applied to the exact curl projection gives

$$
\sum_{\substack{q\\\mathrm{all\ lattice\ faces}}}\Pi_{pq}^2
=\Pi_{pp}=\frac12,\qquad
\sum_{\substack{q\\\mathrm{all\ temporal\ plaquettes}}}\Pi_{pq}^2
=\int\frac{s_0(s_i+s_j)}{S^2}\,d\omega .
$$

Indeed only temporal planes $0i,0j$ have nonzero Fourier entries in this row, with squared moduli $s_0s_j/S^2,s_0s_i/S^2$. For any two distinct axes, $\int s_0s_i\,d\omega=4$ since $\int s_\alpha\,d\omega=2$. Under probability $s_0s_i\,d\omega/4$ the mean of $S$ is $3+3+2+2=10$, using $\int s_\alpha^2\,d\omega=6$. Jensen’s inequality gives $\int s_0s_i/S^2\,d\omega\ge4/10^2=1/25$, and likewise for $j$. Thus the sum of squared entries over the temporal plaquettes is at least $2/25$ in each spatial row.

On the finite marked family, $2|c_pc_q|\le c_p^2+c_q^2$ bounds each off-diagonal term from below. The resulting diagonal coefficient is at least $2\Pi_{pp}^2-\sum_{q\;\mathrm{marked}}\Pi_{pq}^2$, which is at least $1/2-(1/2-2/25)=2/25$. Therefore

$$
\frac32\sum_{\substack{p,q\\\mathrm{marked\ spatial\ plaquettes}}}
c_pc_q\Pi_{pq}^2\ge
\frac{3}{25}\sum_{\substack{p\\\mathrm{marked\ spatial\ plaquettes}}}c_p^2 .
$$

The numerical constant is independent of the fixed finite support. Passage to the Maxwell lower limit above is proved separately for each such profile.

**Uniformity in a box.** Fix the physical period and a nonnegative mass window $\delta_N\to0$. In a fixed box any violating cutoff and mass subsequence would admit unit coefficient vectors converging along a further subsequence to a unit vector. The masses on this subsequence tend to zero. Joint weak convergence of the two independent slice copies then gives weak convergence of their scaled difference paired with the varying coefficients. Portmanteau and the unit-vector bound above contradict a violation bounded away from $3/25$. Thus the fixed-box lower limit applies to the infimum of the least response eigenvalue over $|m|\le\delta_N$. For each integer radius $j$ select a cutoff threshold beyond which this infimum exceeds $3/25-1/j$ and $N>4j$. Choosing strictly increasing thresholds and retaining each radius until the next threshold proves existence of radii tending to infinity for the prescribed window. The proof gives no quantitative growth rate for these radii.
