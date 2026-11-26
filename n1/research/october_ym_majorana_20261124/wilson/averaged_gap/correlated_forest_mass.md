# A stricter necessary mass bound from the angular integral

Let $x>2$ solve
$$
 \log x-\tfrac16\log 56=1-1/x .                                             \tag{1}
$$
In the [funded forest mass estimate](funded_forest_mass_window.md), every fixed $0\le b_0<2/x$ is allowed. This enlarges the signed source interval at every sampled October prefix. On the original unblocked Wilson trajectory the [necessary bound for a continuum theory with nonzero translations and four real supercharges](../signed_window/necessary_mass_for_supercharges.md) strengthens to
$$
 \liminf_{N\to\infty}\frac{-m_N}{g_N^2}\ge\frac{1}{2x}>\frac{19}{160},
 \qquad g_N^2=4/\beta .                                             \tag{2}
$$
Here the original bare mass is nonpositive. The hypotheses on the vacuum word domain, parity, local counterterms, thermal spin structure and running coupling are those of the cited theorem.

**Trial directions.** Work in one open four-dimensional Neumann rectangle of volume $v$ in the forced conditional law. Suppose its half-Laplacian has a mode of energy at most $u/\beta$. Take the subset $S$ of high-amplitude interior sites and its unit adjoint color directions $n_i$ from [equations (2)–(3) of the forest proof](../signed_window/spacetime_forest_orientation_gap.md). Write $E(S)$ for the number of induced unoriented bonds. After fixing small positive $\epsilon,\alpha$, that proof gives $E(S)\ge(4-8\alpha)v-O(v/B)$ for box side scale $B$, and $\sum_{ij\,\mathrm{bonds\ of}\ S}|n_i-R_{ij}n_j|^2\le2uv/[\beta(1-2\epsilon)^2]$. Here $R_{ij}$ transports color from site $j$ to site $i$. A different trial probability in the angular integral improves the exponent.

For each site choose an isometry $P_i$ from the Euclidean plane onto the tangent plane $n_i^\perp$. Let $A$ be the real symmetric matrix with edge blocks $A_{ij}=P_i^T R_{ij}P_j$, reverse blocks $A_{ji}=A_{ij}^T$, and zero remaining blocks. Its norm is at most eight by the block row and column sums. The bipartition of the open box changes $A$ to $-A$ upon conjugation by alternating signs, also on disconnected $S$. Writing $\|\cdot\|_{\rm HS}$ for the Hilbert–Schmidt norm, the two plane projections give
$$
 \|A_{ij}\|_{\rm HS}^2=1+(n_i\cdot R_{ij}n_j)^2
 \ge 2-|n_i-R_{ij}n_j|^2,\qquad
 \operatorname{tr} A^2=2\sum_{ij\,\mathrm{bonds\ of}\ S}\|A_{ij}\|_{\rm HS}^2\le16v.  \tag{3}
$$
Fix the tilt parameter $\lambda>0$ in the original angular integral and choose a fixed $\tau>0$. On the $2|S|$ tangent coordinates take a centered real Gaussian with precision $2\lambda\beta H$, where $H=(8+\tau)I-A$. Its smallest eigenvalue before multiplication by $2\lambda\beta$ is at least $\tau$. Map its two-component coordinate at each site to the sphere by
$$
 n'_i=\frac{(1-|z_i|^2/4)n_i+P_i z_i}{1+|z_i|^2/4}.                \tag{4}
$$
The sphere probability in this chart is $d^2z_i/[4\pi(1+|z_i|^2/4)^2]$. Subtracting the joint Gaussian differential entropy from the log reciprocal chart density gives relative entropy
$$
 |S|[\log(4\lambda\beta)-1]+\tfrac12\log\det H
 +2\mathbb E\sum_{i\in S\,\mathrm{sites}}\log(1+|z_i|^2/4).        \tag{5}
$$
The last term is bounded by $C_{\tau,\lambda}|S|/\beta$ by the covariance upper bound. No independence of the tangent vectors is needed.

**Bond energy.** On a bond $ij$, set $c=n_i\cdot R_{ij}n_j$. In (4) the longitudinal multiplier is $1-|z_i|^2/2$ up to an error bounded by $|z_i|^4/8$, and the tangent vector differs from $P_i z_i$ by at most $|z_i|^3/4$. Mixed longitudinal and transverse expectations vanish by simultaneous sign reversal of all $z_i$. Gaussian marginal moments and Cauchy–Schwarz bound the remaining per-bond error by $C_{\tau,\lambda}\beta^{-2}$, uniformly in $S$. The expected squared chord exceeds the original squared chord by
$$
 \mathbb E[c(|z_i|^2+|z_j|^2)-2z_i^TA_{ij}z_j]+O_{\tau,\lambda}(\beta^{-2}).
$$
Using $c\le1$ and degree at most eight, the total increase times $\lambda\beta$ is at most
$$
 \tfrac12\operatorname{tr}[(8I-A)H^{-1}]+O_{\tau,\lambda}(v/\beta)
 \le |S|+O_{\tau,\lambda}(v/\beta).
$$
This cancels the $-|S|$ in (5).

If $a_j$ denotes an eigenvalue of $A$, its negative also occurs with the same multiplicity. Concavity of the logarithm gives
$$
 \frac{1}{2|S|}\log\det H
 =\frac{1}{4|S|}\sum_{j\,\mathrm{eigenvalues}}\log[(8+\tau)^2-a_j^2]
 \le\tfrac12\log\left[(8+\tau)^2-\frac{\operatorname{tr} A^2}{2|S|}\right].      \tag{6}
$$
By (3), the trace is at least $4E(S)-2\sum_{ij\,\mathrm{bonds\ of}\ S}|n_i-R_{ij}n_j|^2$. For fixed $\epsilon$, after choosing the high-site deficit $\alpha$ small and taking the cutoff sufficiently large, the trace divided by $2|S|$ is at least $8-16\alpha-o(1)$, since $|S|\le v$. This is the gain from integrating correlated neighboring trial directions.

Apply the entropy inequality to the integral of $\exp[-\lambda\beta\sum_{ij\,\mathrm{bonds\ of}\ S}|n'_i-R_{ij}n'_j|^2]$ over independent uniform sphere directions, using (4) as the trial probability at this fixed link field. Existence of a low mode suffices pointwise, and the bound is independent of the selected frames. For the upper expectation over links the angular variables still have their original independent uniform law. The forced Wilson one-link Laplace bound and the exact Haar forest marginal are therefore unchanged. The $|S|\log(4\lambda\beta)$ in (5) cancels the forest factor up to the component count times $\log(4\lambda\beta)$, which is $o(v)$ by the original coarea inequality. The ratio $|S|/v$ is at least $1-\alpha$ and the subset-count entropy tends to zero with $\alpha$.

Consequently each strict negative value of
$$
 2\lambda u+\tfrac12\log 56-3\log(1+4\lambda/3)                  \tag{7}
$$
proves a uniform $e^{-c v}$ bad-box bound. Indeed choose $\tau>0$ so (6) with $8$ in place of the trace ratio leaves a strict margin, choose $\epsilon,\alpha$ sufficiently small, then fix the geometric box constant and take the cutoff sufficiently large. The covariance and the Taylor remainders in this proof use this fixed positive $\tau$.

**Endpoint.** Writing $y=1+4\lambda/3$, (7) is negative if $u<2[\log y-\tfrac16\log56]/(y-1)$. The derivative of the latter has the sign of $1-1/y-\log y+\tfrac16\log56$, strictly decreasing for $y>1$. Its unique zero above two is (1), and its maximum gives $2/x$. Since $56<64$, the new threshold strictly exceeds the old $2/x_*$. For a rational comparison choose $\lambda=9/4$ and $u=19/40$. Then (7) is $171/80-3\log2-\tfrac12\log(8/7)<0$. Indeed $\log2>2(1/3+1/81+1/1215)$ and $\log(8/7)>2/15$ by the positive series for $\log[(1+t)/(1-t)]$. This proves the strict inequality in (2).

The new exponent is the only change to the [unsigned auxiliary comparison and signed restoration at every funded prefix](funded_forest_mass_window.md). For the original unblocked theory choose $b_0<u<2/x$ and a remaining gap of size $(u-b_0)/\beta$ in the [spacetime thermal parity proof](../signed_window/multiseam_spacetime_thermal_parity.md). Its separated odd reflected words have vanishing norm on a subsequence with $-\beta m_N\le b_0$. The [supercharge argument](../signed_window/necessary_mass_for_supercharges.md) then contradicts nonzero translations on the common domain, proving (2). This exclusion concerns the complete continuum target. The sign of the finite-volume Ward numerator at masses on opposite sides of its own root is still required for B08.

[Independent AI angular and reconstruction review](correlated_trial_entropy_review.md) · [Second independent AI calculation](forest_correlated_trial_review.md) · [Lean check of the spectral sum and strict rational witness](../../october/OctoberForestEntropy.lean) · [Both build receipts](../../october/forest_entropy_replay.json)
