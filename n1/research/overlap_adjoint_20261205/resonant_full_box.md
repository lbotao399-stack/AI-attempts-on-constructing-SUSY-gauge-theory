# The thermal resonance after integrating a complete four-dimensional box

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Input `4bb0a130`. Take the flat thermal exterior and the original full terminal source of the [one-link calculation](resonant_conditional_source.md). Choose a nonwrapping cube of side $2\le L<b=N/32$ away from the temporal seam. Freeze every exterior and boundary edge at its reference value. Integrate **all** other edges of the cube with their original Haar and gauge weights. Denote the resulting vacuum and terminal top integrals by $Z_0^{\rm box}$ and $Z_{\rm top}^{\rm box}$. On the running coupling family, uniformly along sequences satisfying
$$
 L^{26}(\log\beta)^3=o(\beta),
$$
these integrals satisfy
$$
 \lim_{N\to\infty}
 \frac{24\tau_L^2}{N^{12}\beta^2}
 \frac{Z_{\rm top}^{\rm box}}{Z_0^{\rm box}}
 = 2^{-r/2}64^4
 \left|\det_{\rm terminal}\!
 [1+64\mathcal Q(\gamma^\mu\partial_\mu/2)^+\mathcal Q^*]\right|^{1/2}.       \tag{1}
$$
The right side uses the original $r=12\cdot32^4$ rows, the normalized continuum cell average $\mathcal Q$ and the flat Dirac inverse on the complement of its kernel from the cited calculation. It is strictly positive. With $-\Delta_{3,D}$ the nearest-neighbor Dirichlet Laplacian on $\{1,\ldots,L-1\}^3$ (zero boundary values), the coefficient is
$$
 \tau_L=L\langle1,(-\Delta_{3,D})^{-1}1\rangle
$$
in the unweighted counting inner product. In particular the conditional ratio diverges even on these growing complete boxes.

## Haar integral near the flat filling

Use the site gauge equal to the identity on the boundary, with each interior vertex joined to the bottom face by the negative first-coordinate path. Gauge fixing the resulting forest to identity integrates its Haar factors to one by successive left and right translations. Both physical densities are invariant under these interior site gauges, including when the terminal root or its tree edges are inside the box. On the remaining links use the chart $U_e=\exp(i x_e\cdot\boldsymbol\sigma)$ with the Pauli matrices and the fundamental chord; extend $x$ by zero on the forest and boundary. For a face, $(dx)_f$ denotes the signed oriented sum of its four link coordinates. The Wilson energy $E$ is the sum of its fundamental plaquette deficits.

For each off-forest edge, close it into a loop using its forest paths to the boundary and the boundary tree in the [directional box proof](directional_massless_source_moments.md). Boundary transports are identity. Root paths have at most five coordinate runs. Their interchange into coordinate order fills each such loop by a bounded number of rectangles of area at most $L^2$, all in the cube. The face multiplicities are bounded. Telescoping conjugated face products and applying Cauchy–Schwarz, or using the oriented linear sum on the same rectangles, gives
$$
 \max_e\|1-U_e\|\le CL\sqrt E,\qquad
 \max_e |x_e|\le CL\|dx\|_2\quad\text{on the full real forest slice}.       \tag{2}
$$
Thus $d$ is injective on that slice. Its centered Gaussian with density proportional to $\exp[-\beta\|dx\|_2^2/2]$ uses the full three real components on each remaining edge.

Fix a sufficiently large constant $K$ and put $R=K L^4\log\beta/\beta$. On $E\le R$, (2) puts every coordinate in the principal chart with $\rho=\max_e|x_e|\le C_K L^3\sqrt{\log\beta/\beta}$. For four small link exponents the Taylor series of their plaquette gives $1-\tfrac12\operatorname{Tr}U_f=|(dx)_f|^2/2+O(\rho^3)$, uniformly in the face. There are at most $CL^4$ faces. The original collar factor divided by its value at the identity and the Haar Jacobian divided by its density at zero both have logarithm $O(\rho^2)$ per factor, by smooth centrality and the exponential-coordinate Haar formula. The uniform logarithmic error in replacing the gauge density by the Gaussian times the constant Haar densities is bounded by
$$
 C_K\beta L^4\rho^3+C L^4\rho^2=o(1).
$$
In the first term the bound on $\rho$ gives $C_K L^{13}(\log\beta)^{3/2}/\sqrt\beta$. Conversely the real Gaussian event $\|dx\|_2^2/2\le R/2$ lies in this chart and in $E\le R$ for all sufficiently large $N$, by the linear half of (2) and the same expansion. The Gaussian probability of its complement is at most $2^{CL^4}\exp[-\beta R/4]$ by the chi-square exponential moment at $1/4$ (increasing the absolute constant in $2^{CL^4}$ if necessary).

Divide out the common flat plaquette weights. Under Haar measure the integral on $E>R$ is at most $e^{-\beta R}$, since $0\le w(U_f)/w(1)\le1$. The unrestricted gauge normalizer is at least $\exp[-C L^4\log\beta]$: restrict the raw free edges to chord balls of radius $\beta^{-1/2}$ and use their volume, inner collar positivity and $\beta E\le CL^4$. The same bound follows on the forest slice. The normalized real tail therefore absorbs both $e^{C_r L^4}$ and any fixed power of $\beta$ used below by choosing $K$ sufficiently large. Combined with the Gaussian tail, these estimates also show that the original gauge normalizer divided by the forest Gaussian integral with its constant Haar densities tends to one.

## Four linear fluxes of the relative Gaussian

Write $S_\mu=\sum_{e\parallel\mu}x_{e,1}$ for the sum over positive free cube edges in direction $\mu$, extended by zeros, with colour coordinate one along the seam generator. A relative site gradient vanishing on boundary sites contributes zero by telescoping each longitudinal line. On the real space with all internal edges restored the kernel of $d$ consists of these gradients: subtract the unique relative gradient setting the forest components to zero, then apply (2). Write $a_\mu$ for the scalar edge array equal to one on the internal positive $\mu$-edges and zero elsewhere. Use the counting inner product on edges and faces to form the transpose $d^*$.

Let $u=(-\Delta_{3,D})^{-1}1$. On each positive $\mu$-edge put $u(x_\perp)$, independent of the longitudinal coordinate, and put zero on all other edges, obtaining $h_\mu$. The internal $\mu$-edges have longitudinal coordinate $0,\ldots,L-1$ and transverse coordinate in $\{1,\ldots,L-1\}^3$. On these edges $(d^*d h_\mu)_e=(-\Delta_{3,D}u)(x_\perp)=1$. On an internal $\nu$-edge, $\nu\ne\mu$, the two adjacent $\mu\nu$ faces have opposite signs in $d^*$ and identical transverse difference. Thus $d^*d h_\mu=a_\mu$. Subtracting a relative gradient puts $h_\mu$ into the Gaussian forest slice without changing $dh_\mu$ or any $S_\nu$. The restricted inverse quadratic form therefore gives exactly
$$
 \beta\,\mathbb E_{\rm Gauss}(S_\mu S_\nu)
 =\langle a_\nu,h_\mu\rangle=\delta_{\mu\nu}\tau_L,\qquad
 \mathbb E_{\rm Gauss}|S|^4=24(\tau_L/\beta)^2 .                          \tag{3}
$$
Here $|S|$ is the Euclidean length of the four direction sums and the factor is $4\cdot3+4\cdot3$ from the diagonal and ordered off-diagonal Gaussian fourth moments.

The Dirichlet sine eigenfunctions have one-dimensional norm factor $(2/L)^{1/2}$ and eigenvalues $4\sin^2(\pi j/2L)$ in each coordinate. The sum of the sine over internal sites is zero for even $j$ and $\cot(\pi j/2L)$ for odd $j$. Consequently
$$
 \lim_{L\to\infty}\frac{\tau_L}{L^6}
 =\frac{512}{\pi^8}
 \sum_{\substack{j_1,j_2,j_3\ge1\ {\rm odd}\\{\rm Dirichlet\ modes}}}
 \frac{1}{j_1^2j_2^2j_3^2(j_1^2+j_2^2+j_3^2)} .                         \tag{4}
$$
Indeed the finite series for $\tau_L/L^6$ has prefactor $8/L^8$ times the product of the three squared cotangents divided by the sum of the three eigenvalues. The bound $\sin(\pi j/2L)\ge j/L$ gives a summable majorant for all $1\le j<L$. The positive first mode in (4) and the finitely many small $L\ge2$ give $c L^6\le\tau_L\le C L^6$ throughout.

## The two physical densities in the same integral

At the flat reference let $V=N^4$, $p'_* = |\det' D_*|^{1/2}$, and $T_*$ be the complete terminal density. Keep the positive weight $B$ equal to $\sqrt V$ on the eight constant zero modes and $|D_*|^{-1/2}$ on their complement. The [one-link proof](resonant_conditional_source.md) bounds every endpoint column of $B(z-H_*)^{-1}$ on the Wilson contour by a common constant, uniformly in location and $N$. In the small chart write $s=\sum_{e\ {\rm off\ forest}}|x_e|\le CL^4\rho$. In the bilateral resolvent formula the linear Wilson stencil costs $Cs$ in weighted trace norm, by the fixed endpoint ranks and the same estimate on adjoints. Its link Taylor remainder costs $C\sum_e |x_e|^2$. The quadratic resolvent term costs $Cs^2$ by the two marked Hilbert–Schmidt factors and the bounded outgoing resolvent. Thus the weighted trace perturbation is $O(s)$ there with Taylor remainder $O(s^2)$. On the entire admitted fiber the bound is $C L^4$: compress the middle factor $\Delta H+\Delta H(z-H)^{-1}\Delta H$ to the union of endpoints, where its norm is bounded and the squared marked Hilbert–Schmidt norms are at most $C L^4$.

On $E\le R$ one has $s\le C_K L^7\sqrt{\log\beta/\beta}=o(1)$. The complementary block of $BDB$ is consequently invertible with absolute determinant between $e^{-Cs}$ and $e^{Cs}$. Its eight-mode Schur complement is its linear compressed derivative up to operator norm $Cs^2$. That derivative is
$$
 \tfrac12(\gamma^\mu S_\mu)\,\operatorname{ad}(i\sigma_1)
              \big|_{\rm reversed\ colour\ plane}.
$$
The matrices on the two factors commute. The Euclidean Clifford relation and the two colour singular values equal to two give eight singular values $|S|$, including the time-direction hops in the seam-free cube. Thus $V^4p/p'_*$ lies between $e^{-Cs}(|S|-Cs^2)_+^4$ and $e^{Cs}(|S|+Cs^2)^4$. Globally $V^4p/p'_*$ is at most $e^{CL^4}$ by the preceding trace bound about a contraction. With (4),
$$
 \frac{s^2}{\sqrt{\tau_L/\beta}}
 \le C_K\frac{L^{11}\log\beta}{\sqrt\beta}=o(1)
 \quad(E\le R).
$$
Under the Gaussian, every fixed moment of $|S|/\sqrt{\tau_L/\beta}$ is bounded by (3) and Gaussian scaling. Its fourth moment on the discarded Gaussian tail tends to zero after this rescaling by Cauchy–Schwarz and the eighth moment. The uniform density comparison, the two fourth-power bounds and the real tail therefore give
$$
 \frac{V^4\beta^2}{p'_*\tau_L^2}\,\mathbb E_{\rm gauge}p\longrightarrow24 .
$$

For the full terminal source, the one-sided marked columns of the lifted reference inverse are uniformly bounded by the one-link proof. The determinant comparison costs $Cs$ for the overlap and $C_rs$ for the change of terminal paths: each path visits an edge at most once and $t\|(D_*+tQ_*^*Q_*)^{-1}\|\le C$. Thus on $E\le R$, $|\log(T_b/T_*)|\le C_rs$. On the whole fiber, summing the marked stencil costs $CL^4$ and the two rank-$r$ projections cost $C_r$. This bounds $T_b/T_*$ by $e^{C_r(1+L^4)}$ also at singular outgoing fields. The real-tail bound gives $\mathbb E_{\rm gauge}T_b/T_*\to1$. Finally $N^4 T_*/p'_*$ tends to the right side of (1) by the flat terminal determinant limit. Taking the ratio gives (1).

For each finite cutoff the strict lower bound at the specified exterior persists on an open neighborhood by continuity of both raw integrals and positivity of their denominator there. Equation (1) concerns this conditional prescription. A probability estimate under the physical exterior marginal is still needed to decide unrestricted source normalization.
