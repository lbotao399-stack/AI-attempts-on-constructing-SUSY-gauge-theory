# A correlated spherical trial for the Wilson forest estimate

Use the original [spacetime forest proof][forest], its four-dimensional open box of volume $v$, and its high-amplitude core $S$ with $s=|S|$. For each induced edge $xy$ let $R_{xy}$ be its orthogonal adjoint transport. A low box mode supplies unit directions $n_x$, total squared chord $\sum_{xy}|n_x-R_{xy}n_y|^2\le 2uv/[\beta(1-2\epsilon)^2]$, and at least $(4-8\alpha)v-O(v/B)$ induced edges, where $B$ is the box side scale. At each strict margin one may make $\epsilon,\alpha$ fixed and sufficiently small, followed by $B\to\infty$. The small-component and subset entropy bounds of the forest argument remain unchanged.

### Fixed covariance with nearest-neighbor correlations

At each vertex take an isometry $P_x:\mathbb R^2\to n_x^\perp$. On the direct sum of these coordinate planes let $A_{xy}=P_x^T R_{xy}P_y$ on an edge and zero otherwise, with $A_{yx}=A_{xy}^T$. The graph has degree at most eight, so $\|A\|\le8$. Alternating the signs on the two parity classes conjugates $A$ to $-A$. For $c_{xy}=n_x\cdot R_{xy}n_y$,
$$
\|A_{xy}\|_{\rm F}^2=1+c_{xy}^2,\qquad
\operatorname{tr}A^2=2\sum_{xy\;\mathrm{edges}}(1+c_{xy}^2)\le16s .
$$
These identities follow by multiplying the two orthogonal projections onto the tangent planes. All Gaussian comparisons below are pointwise lower bounds on the positive direction integral $J_S$. The hypotheses only require existence of the low directions at that fixed gauge configuration; no gauge-dependent density is inserted into the subsequent upper expectation of $J_S$.

For $0<\rho<1/8$ use the joint centered Gaussian in the tangent variables $z_x$ with covariance $(I+\rho A)/(2\mu\beta)$, $\mu>0$. Its covariance eigenvalues are strictly positive. Its marginal at every site has density $(\mu\beta/\pi)\exp(-\mu\beta|z_x|^2)$. Map each site to the sphere by
$$
n'_x=\frac{(1-|z_x|^2/4)n_x+P_xz_x}{1+|z_x|^2/4},\qquad
d\omega(n'_x)=\frac{d^2z_x}{4\pi(1+|z_x|^2/4)^2}
$$
with probability sphere area $d\omega$. The omitted antipode has area zero. The relative entropy against independent sphere area is exactly
$$
s[\log(4\mu\beta)-1]-\tfrac12\log\det(I+\rho A)
+2\sum_{x\in S}\mathbb E\log(1+|z_x|^2/4).
$$
The last sum including its factor two is at most $s/(2\mu\beta)$. By the paired spectrum,
$$
-\tfrac12\log\det(I+\rho A)
=-\tfrac14\operatorname{tr}\log(I-\rho^2 A^2)
\le\frac{\rho^2\operatorname{tr}A^2}{4(1-64\rho^2)}.
$$
At $\rho=1/16$ this is at most $s/48$.

In a single edge expectation the normal-tangential cross terms vanish under simultaneous Gaussian sign reversal. Expanding the even normal coefficient gives $1-|z_x|^2/2+O(|z_x|^4)$, and the tangent coefficient differs from $z_x$ by at most $|z_x|^3/4$. Gaussian moments and Cauchy–Schwarz give, uniformly over the edge, directions, dimension of the full graph, and transport,
$$
\mathbb E|n'_x-R_{xy}n'_y|^2
=|n_x-R_{xy}n_y|^2+
\frac{2c_{xy}-\rho(1+c_{xy}^2)}{\mu\beta}+O(\beta^{-2}).
$$
The quadratic in the numerator is increasing on $[-1,1]$ and is at most $2(1-\rho)$. There are at most $4v$ edges. Combining this estimate with the entropy by the variational lower bound on $J_S$, then using the original forest upper estimate with $\mu=8\lambda$, gives for $\rho=1/16$ the limiting upper log-probability rate
$$
2\lambda u+\log8+3\log[3/(3+4\lambda)]-\tfrac1{24}.
$$
The loss from the size fraction $s/v$, geometry parameters, finite $\beta$ and subset union can be made arbitrarily small at a fixed strict margin. Thus $b_0<2/x$ suffices for the unique $x>2$ with $\log(x/2)+1/72=1-1/x$. This $x$ is smaller than the old $x_*$ because $\log(x/2)-1+1/x$ is strictly increasing on $(2,\infty)$.

### A regularized inverse giving a stronger fixed coefficient

Choose $a>8$ fixed. For the same local frames and $A$, use instead a centered Gaussian of covariance $[2\lambda\beta(aI-A)]^{-1}$ at fixed $\lambda>0$. Its norm is at most $[2\lambda\beta(a-8)]^{-1}$. All two-site fourth-moment remainders are therefore bounded by $C_{a,\lambda}\beta^{-2}$. The exact entropy after the same stereographic change is
$$
s\log(4\lambda\beta)-s+\tfrac12\log\det(aI-A)
+2\sum_{x\in S}\mathbb E\log(1+|z_x|^2/4).
$$
The last term is at most $C_{a,\lambda}s/\beta$. For arbitrary Gaussian marginal covariance the edge expansion is
$$
\mathbb E|n'_x-R_{xy}n'_y|^2
=|n_x-R_{xy}n_y|^2+
\mathbb E\!\left[c_{xy}(|z_x|^2+|z_y|^2)-2z_x^T A_{xy}z_y\right]
+O_{a,\lambda}(\beta^{-2}).
$$
Since $c_{xy}\le1$ and each degree is at most eight, the summed quadratic term multiplied by $\lambda\beta$ is at most
$$
\lambda\beta\,\mathbb E[z^T(8I-A)z]
\le\lambda\beta\,\mathbb E[z^T(aI-A)z]=s.
$$
This cancels the $-s$ in the entropy. On the low mode, $1+c_{xy}^2\ge2-|n_x-R_{xy}n_y|^2$, so
$$
\frac{\operatorname{tr}A^2}{2s}\ge8-16\alpha-O(B^{-1})-O(\beta^{-1}).
$$
The paired spectrum and Jensen's inequality for $\log$ give
$$
\frac{\log\det(aI-A)}{2s}
=\frac{1}{4s}\operatorname{tr}\log(a^2I-A^2)
\le\frac12\log\left(a^2-\frac{\operatorname{tr}A^2}{2s}\right).
$$
The direction entropy's $s\log(4\lambda\beta)$ again cancels against the exact Haar forest except for the original component cost $c(S)\log(4\lambda\beta)=o(v)$. Choose $a>8$ sufficiently close to eight and the geometric losses sufficiently small for the prescribed strict margin, prior to taking $\beta\to\infty$. The upper rate can be made arbitrarily close from above to
$$
2\lambda u+\tfrac12\log56+3\log[3/(3+4\lambda)] .
$$
Writing $x=1+4\lambda/3$ gives the admissible threshold
$$
\sup_{x>56^{1/6}}\frac{2\log(x/56^{1/6})}{x-1}=\frac{2}{x_{56}},
\qquad \log(x_{56}/56^{1/6})=1-1/x_{56}.
$$
The numerator of the derivative of the quotient has the sign of $1-1/x-\log(x/56^{1/6})$, strictly decreasing above one. This gives its unique maximum at $x_{56}>56^{1/6}$. The gain relative to the uncorrelated exponent is $\log8-\tfrac12\log56=\tfrac12\log(8/7)>1/24$, since $\log(1+1/7)>1/8$. Thus this fixed threshold strictly strengthens the preceding root bound.

### Conditional measures

The upper forest marginal and successive staple estimates use the original independent uniform sphere directions before Jensen and the actual positive forced law. The tangent-frame change alters neither calculation. Orthogonal frame changes conjugate $A$ by a sitewise orthogonal map. Temporal spin signs can be removed in the open Neumann box by site signs, and the identities above also hold for every orthogonal transport. The forest density always uses $SU(2)$ link variables.

For each $b_0<2/x_{56}$ choose $b_0<u<2/x_{56}$. The forest probability is $e^{-c_{b_0}v}$ before the established terminal comparison, so the [funded all-prefix deletion and normalization][funded] apply unchanged. On the original bare thermal Wilson family, $\beta=4/g_N^2$ gives the strengthened necessary bound $\liminf(-m_N/g_N^2)\ge1/(2x_{56})$ under the [original OS hypotheses][os]: a nonpositive bare-mass sequence, the stated polynomially bounded local renormalized words, their dense reconstructed domain, and a nonzero physical translation generator for the supersymmetric limit. The clamped all-prefix sign theorem has its own signed partition and source estimates.

[forest]: ../signed_window/spacetime_forest_orientation_gap.md
[funded]: funded_forest_mass_window.md
[os]: ../signed_window/necessary_mass_for_supercharges.md
