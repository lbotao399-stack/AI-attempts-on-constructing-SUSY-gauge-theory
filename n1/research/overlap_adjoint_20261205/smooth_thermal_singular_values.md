# Physical singular values of the half-normalized overlap on a smooth connection

Issue #305, C14, input main `e05c189cb8ded6481b8436b9335dc703c5a62e45`. Li Botao (operator), OpenAI Codex (derivation). Take true edge transports of one fixed smooth $SU(2)$ connection on the unit flat four-torus, in the adjoint bundle and the original thermal spin structure. For the lattice overlap $D$ of side $N$, every fixed ordered singular value, counted with its full complex multiplicity, satisfies
$$
 \lim_{N\to\infty} 2N\sigma_j(D)=\sigma_j(\gamma^\mu\nabla_\mu).       \tag{1}
$$
Here $\gamma^\mu\nabla_\mu$ is the continuum covariant Dirac operator with the same Euclidean Clifford action. The factor two comes from the donor [overlap definition, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63). This claim holds for each fixed smooth connection; no uniform curvature hypothesis on the interacting gauge integral is inferred.

### Consistency on smooth tests

Write $a=1/N$ and $J_N f(x)=a^2 f(x)$ in unitary site frames for the samples of a smooth section. The lattice norm is the original unweighted sum of squared coordinate norms, so $\|J_N f\|\to\|f\|_{L^2}$. Let $A=H_0$ be the [November Wilson matrix, lines 37–48](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L48), $S=(A^*A)^{1/2}$, so $2D=1+AS^{-1}$. Taylor expansion along a covariant edge, including the spin transition on an edge across the period, gives
$$
 A J_N f=-J_N f+aJ_N(\gamma^\mu\nabla_\mu f)+O_f(a^2),\qquad
 A^* J_N f=-J_N f-aJ_N(\gamma^\mu\nabla_\mu f)+O_f(a^2).
$$
The two shifts in each Wilson scalar average cancel the linear derivative; their half-difference retains it. The norm errors are uniform in $N$ for the fixed smooth test, by Taylor's integral remainder in smooth local frames. Since $\|A\|\le7$, composition gives $(A^*A-1)J_Nf=O_f(a^2)$. The gap $S\ge1/\sqrt2$ holds eventually. The identity $S^{-1}-1=-S^{-1}(1+S)^{-1}(S^2-1)$ gives the same error for $(S^{-1}-1)J_N f$. Thus
$$
 2NDJ_Nf=J_N(\gamma^\mu\nabla_\mu f)+O_f(N^{-1}),\qquad
 2ND^*J_Nf=-J_N(\gamma^\mu\nabla_\mu f)+O_f(N^{-1}).                \tag{2}
$$
The second equality uses $D^*=\mathrm{chir}\,D\,\mathrm{chir}$.

### Compactness and the spectral comparison

For normalized lattice vectors $v$ with $N\|Dv\|$ bounded, the [local Wilson form estimate, equation (3)](plaquette_low_mode_count.md) gives
$$
 \tfrac12\|\nabla_U v\|^2\le14\|Dv\|^2+30 e\|v\|^2,qquad
 e=\max_p\|1-\operatorname{Ad} U_p\|\le C a^2 .
$$
Here $\nabla_U$ stacks the four unscaled forward differences and $C$ depends on the fixed smooth connection. This implies strong $L^2$ precompactness in local frames for the piecewise constant extensions of $a^{-2}v$. For details, localize by a smooth partition of unity in trivializing charts with closures in larger charts. On each such chart the unscaled difference of a unitary transport from identity is bounded by a fixed multiple of $a$. Differences of the cutoff also cost a fixed multiple of $a$. Consequently the piecewise constant extensions of each localized sequence have uniformly bounded $L^2$ norms and $L^2$ first difference quotients with physical denominator $a$. Multilinear interpolation on the elementary cubes has bounded $H^1$ norm: each derivative is a convex average of parallel edge difference quotients, and their squared integrals are bounded by the sum of squared difference quotients times $a^4$, with fixed finite multiplicity. Its $L^2$ distance from the piecewise constant extension is bounded by a fixed multiple of $a$ times those derivative bounds, by telescoping between cube corners. Rellich compactness on finitely many charts gives a common strongly convergent subsequence. Smooth unitary transition matrices vary by at most $O(a)$ inside a cube, so the chart limits define one section, retaining norms and inner products. The thermal seam is a transition in this argument.

For the upper limit in (1), sample the first $j$ continuum singular vectors. They are smooth by elliptic regularity, and (2) and convergence of their Gram matrices give the singular-value min–max upper bound. For the lower limit, along a subsequence realizing the lower limit take the first $j$ orthonormal lattice right singular vectors. The upper bound and compactness give $j$ orthonormal strong limits. For every fixed linear combination of these vectors, testing its scaled lattice image against $J_N f$ and using the adjoint identity in (2) identifies the distributional limit with the continuum Dirac image. The norm of that image is bounded by the lower limit of $2N\sigma_j(D)$ times the coefficient norm, by weak lower semicontinuity or $L^2$ duality on smooth tests. Apply continuum min–max on this $j$-space. This proves (1) and compactness of lattice zero modes into the continuum kernel. In particular if the smooth index equals the continuum nullity in absolute value, [the index bridge](smooth_index_bridge.md) gives exact equality of the two nullities at every sufficiently large cutoff, with a positive lower bound for $2N$ times the next singular value.
