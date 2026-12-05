# Charged-source comparison with physical-size link noise across both cuts

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Keep the charged thermal history and the two reflected neutral centers of [the original patch comparison](charged_double_vacuum_patches.md). At each of the $4N^4$ positive links take an independent fundamental ball of the **same** radius $c/N$ about its central transport, including every link meeting either time cut. Write $Z_1,Z_2$ for the original massless vacuum integrals over the two resulting neutral patches, and $\mathcal C_N$ for the charged patch. For sufficiently small fixed $c>0$, the physical strength $x_b=2/(b+1)$ at $N=32b$, the first detected four-mode coefficient $B$, and the full terminal source density $T_b$ satisfy
$$
 c_1\sqrt{Z_1Z_2}\le\int_{\mathcal C_N}x_b^2B\,d\mu_\beta
       \le C_1\sqrt{Z_1Z_2},\qquad
 c_2\sqrt{Z_1Z_2}\le\int_{\mathcal C_N}T_b\,d\mu_\beta
       \le C_2\sqrt{Z_1Z_2}.
$$
Here $d\mu_\beta$ is the original plaquette weight times product Haar measure and $\beta=4\log N/K_0$ on the prescribed trajectory. Both vacua are positive, while $p=\operatorname{Pf}(CD)$ vanishes on the whole charged patch. The same result holds if a reflection-invariant subset of links is fixed at its central value on all patches and integrated links use normalized Haar on their balls. In that version $Z_i$ and the source integrals are defined with those same conditional link measures.

### Massive determinant and the two neutral gaps

At a fixed smooth center the positive-mode count obeys $K_t\le A(1+Nt)^4$. The overlap changes in norm by at most $C c/N$ anywhere in a patch, by its gapped Wilson contour. Thus the count persists, as do both neutral first gaps in units $1/N$ and the fifth gap and exact quartet at the charged center. The physical row map on the quartet retains its positive least singular value by the projection and path bounds in [the patch proof](charged_double_vacuum_patches.md). The comparison $G_3=p_{1/N}^3p_{\sqrt3/N}/p_{\sqrt2/N}^3$ is consequently comparable in both directions with $p$ on each neutral patch, and with each of $x_b^2B,T_b$ on the charged patch. The zero-mode factor of $G_3$ is exactly $3/(8N^2)$ there. It remains to compare the integrals of $G_3$ on the four histories comprising the charged patch, its time reflection, and the two neutral doubles. Reflection preserves the massive singular values and Haar, including inversion of reversed links.

### Local dependence of the gauge integrals

Use normalized independent Haar on the balls in this argument. The omitted ball-volume factors agree at the end. For $0\le u\le1$ tilt the independent law by the product of $(W_\beta(U_p)/W_\beta(1))^u$ over faces, where $W_\beta$ is the physical plaquette weight. Denote each normalized expectation by $\mathbb E_u$. Every plaquette lies within $C/N$ of identity throughout all four patches. The central inversion-even smooth weight and its explicit Wilson factor give
$$
 |\log(W_\beta(U_p)/W_\beta(1))|\le C(1+\beta)/N^2 .
$$
Changing one conditioning link can affect the single-link conditional distribution at another link only if they share a plaquette. Its total variation change is at most $C(1+\beta)/N^2$: the two conditional densities relative to the same Haar ball differ, after their normalization, by ratios between $e^{-C(1+\beta)/N^2}$ and $e^{C(1+\beta)/N^2}$. Each link has a fixed maximum number of neighbors. A symmetric matrix with this bound on neighboring pairs and zero otherwise majorizes the influences. Both maximum row and column sums are eventually at most $1/2$.

For clarity, couple two finite-volume single-link heat baths by using the same random update site and a maximal coupling for its conditional law. On links where base measures and local interactions agree, the chance of a disagreement at the updated site is at most the sum of its neighboring disagreement probabilities times their influence bounds. On sites with different specifications use one as the bound. Iterating at stationarity, or taking time averages of the iterated coupling with stationary individual marginals, bounds disagreements at distance $l$ in the link-neighbor graph from any changed specification by $2(1/2)^l$. Indeed successive powers of the influence majorant have row sums at most $(1/2)^j$, and a path reaching the changed specifications needs at least $l$ steps. Common fixed links can be treated as one-point conditional laws. The same coupling with one different pinned coordinate has total expected propagated disagreements at most the corresponding column sum of the inverse geometric series, at most two including the pinned coordinate. This follows also by iteration with the pinned discrepancy set to one throughout.

For each site on the oriented input pair (charged, reflected charged), compare its two local rules with those on the sewn pair. At sites well inside one half, choose the matching half; at sites near a cut all four centers agree in a flat collar of fixed physical width. Thus for each site there is a permutation of the paired sites' copy labels under which the link specifications agree on a ball of radius $4\rho N$ for a fixed $\rho>0$ sufficiently small. Take $\rho$ smaller if needed for plaquette stencils and the bounded step length in the link-neighbor graph. On the ball of radius $\rho N$ the marginal laws then differ by at most $C N^4e^{-dN}$ in total variation. The physical antiperiodic seam has the same position in each compared field. For the initially reflected field its isolated partition function is the original one by reflection, so no time-reflection rule on individual approximants is needed.

The derivative in $u$ of each log gauge integral is the sum of expectations of the single-face log weights just bounded. Pair these expectations at each centered face. Integrating their exponentially small discrepancy from $u=0$, where all four normalized Haar integrals equal one, to $u=1$ yields a log ratio of gauge partition products tending to zero. The common factors $W_\beta(1)^{6N^4}$ restore the original weight. For the same paired laws at $u=1$, apply [the universal local trace approximation](physical_range_mass_log.md) at the three masses with the chosen $\rho$. All site approximants have absolute value at most $C(1+\log N)$. Their expectation errors from the mismatched exteriors sum to at most $C N^8(1+\log N)e^{-dN}$. The four complete logarithms therefore obey
$$
 \left|\mathbb E_1\log G_3(U)+\mathbb E_1\log G_3(V)
 -\mathbb E_1\log G_3(W_1)-\mathbb E_1\log G_3(W_2)\right|\le C ,
$$
where each expectation uses its own normalized patch gauge law. The absolute total trace remainders account for the bounded error.

### Passing from log means to the original partition integrals

On any patch the [single-link force estimate](physical_patch_link_force_review.md) bounds the derivative of each $\log p_m$ in any unit link direction by $C/N$. A geodesic through the center of the Haar ball connects two values of one link with total length at most $C c/N$. Thus changing this coordinate changes $\log G_3$ by at most $C/N^2$. Reveal the random links successively under $\mathbb E_1$. With an arbitrary previously revealed prefix fixed, the column coupling above bounds the oscillation of the conditional expectation at the next coordinate by $2C/N^2$. This uses telescoping of a function with uniformly bounded one-coordinate oscillations on the product support. The centered Doob increment with that conditional range has exponential moment at most $\exp((2C/N^2)^2/8)$ by Hoeffding's lemma. Iterating over at most $4N^4$ links, and using Jensen for the other direction, gives
$$
 0\le\log\mathbb E_1 G_3-\mathbb E_1\log G_3\le C'.
$$
Combining the last two inequalities with the gauge partition comparison, exponentiating and taking the positive square root proves both claimed inequalities. This uses all independently varying cut links on the declared patch. A uniform source bound on its complement in the original measure remains open.

Signed by OpenAI Codex.
