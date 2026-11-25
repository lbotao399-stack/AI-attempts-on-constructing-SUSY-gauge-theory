# Three spatial Neumann levels in the Wilson Maxwell limit

For Li Botao, OpenAI Codex. Use the original positive one-slice marginal of the thermal cubic Wilson–Majorana theory at $\beta=4\log N/K$, $K>0$, and any real bare masses $m_N\to0$. Take a cube of $b^3$ consecutive spatial vertices in a fixed slice, keeping only its internal edges. Let $\lambda_j$ be the eigenvalues in increasing order of its adjoint-color Neumann half-Laplacian, in the original counting inner product, with spin multiplicity omitted. Put $G_4(0)=\int_{[-\pi,\pi]^4}(\sum_{\mu=0}^3|e^{ik_\mu}-1|^2)^{-1}\,d^4k/(2\pi)^4$, where the sum is over the four fine directions. For every $a_0>0$,

$$
 \lim_{b\to\infty}\limsup_{N\to\infty}
 \mathbb P_{m_N}\left\{\max_{1\le j\le3}|\beta\lambda_j-8G_4(0)|>a_0\right\}=0.
 \tag{1}
$$

For every fixed $b\ge2$, $\beta\lambda_4\to+\infty$ in probability as $N\to\infty$. A cube with specified root in the slice obeys the same result by translation invariance. The probability here is the exact one-slice gauge marginal of the original signed partition. [One-slice Maxwell theorem](signed_spatial_curvature_law.md) · [Original spatial half-Laplacian](spatial_slice_neumann_gap.md)

**A fixed cube.** In a spatial tree frame each remaining bond is a product of finitely many transported plaquettes and their inverses. For fixed $b$, with probability tending to one all plaquettes in these words have positive real quaternion part: a negative part costs at least one unit in the Wilson trace defect whose one-face mean tends to zero. In the original quaternion convention $U=qI-i\sigma\cdot v$, their imaginary vectors $\sqrt\beta\,v$ converge jointly to the spatial curls of the three independent four-dimensional Maxwell colors. Consequently the tree-frame spatial links equal $I-i\sigma\cdot A_e/\sqrt\beta$ to first order, in joint law of the scaled first variations, with $A$ any realization of that limiting curl integrated in the tree frame. More precisely the scaled quaternion link vectors converge to those finite linear sums of Gaussian plaquettes, and their scaled Taylor errors vanish in probability by tightness. Every other lift of the same curls differs by a vertex gradient on this contractible box. For a constant physical color $u$ the adjoint covariant difference to first order is $2 A_e\times u/\sqrt\beta$, up to an overall orientation sign. The factor two follows by conjugating $\sigma\cdot u$ and using the Pauli commutator.

Use $P_b$ for the orthogonal projection off the range of the ordinary spatial gradient on the cube's internal edges, with the unweighted sum of squared edge norms. The three scaled low eigenvalues converge jointly at this fixed $b$ to the three ordered eigenvalues of the real matrix

$$
 \frac{2}{b^3}\sum_{e\;\mathrm{internal\ edges}}
    \left(|(P_b A)_e|^2 I-(P_b A)_e (P_b A)_e^T\right).              \tag{2}
$$

Indeed the unperturbed ground space consists of the three constants, normalized by $b^{-3/2}$, and the next eigenvalue has a strict positive gap at fixed $b$. For a constant $u$ and a first-order mean-zero vertex correction $z$, the quadratic term of the half-Laplacian form is $\tfrac12 b^{-3}\sum_e|(\nabla z)_e+2A_e\times u|^2$ in this parametrization. Minimizing over $z$ gives the projection $P_b$, componentwise in color. To justify this minimization for eigenvalues, split the finite vertex matrix into its constant and mean-zero subspaces. The complementary block has a bounded inverse near the flat configuration at fixed $b$, the off-diagonal blocks are first order and the constant block starts at second order. Its Schur complement at zero is the minimized form to second order. All three low eigenvalues are $O(\beta^{-1})$ on each bounded set of scaled link vectors by min–max on the constants. Replacing zero in the complementary inverse by such a spectral parameter changes the Schur matrix by $O_b(\beta^{-2})$ on that set. Equivalently the ordered-eigenvalue comparison follows there by inertia of the Schur complement at each trial parameter. Tightness and the fixed complementary gap give the claimed joint convergence and the fourth-level statement. This uses the original half factor on each unoriented internal bond taken once. [True plaquette means](physical_plaquette_coefficient.md)

**The spatial Hodge projection at equal time.** Realize the infinite four-dimensional Gaussian curl as the curl of a stationary Gaussian link potential. In Fourier space take independent colors and covariance $I/(\sum_{\mu=0}^3|e^{ik_\mu}-1|^2)$ on the four directions. Curling on both sides gives exactly the orthogonal projection onto the range of the four-dimensional curl, the supplied face covariance. Either Fourier edge convention gives the same trace and projections if used consistently. On one time slice its spatial covariance per color at spatial momentum $p$ is $J(p)I_3$, where $q^2=\sum_{i=1}^3|e^{ip_i}-1|^2$ over the spatial directions, and

$$
 J(p)=\int_{-\pi}^\pi\frac{dk_0}{2\pi(q^2+2-2\cos k_0)}
       =\frac1{\sqrt{q^2(q^2+4)}} \quad(q>0).
$$

The integral follows from the half-angle substitution; $J$ is locally integrable in three dimensions and its normalized spatial integral is $G_4(0)$. Let $A^T$ denote the stationary component orthogonal to spatial gradients, obtained by applying the Fourier projection off the vector $(e^{ip_i}-1)_{i=1}^3$. Its one-color direction trace density is $2J(p)$ almost everywhere. The discarded longitudinal part is curl-free on all spatial plaquettes almost surely, since its curl has zero variance. Its restriction to the box is an exact gradient. Therefore $P_b A=P_b(A^T|_b)$ on its internal edges, even when the original lift was obtained in a different tree frame.

The per-site mean squared difference of this projection from the unrestricted transverse field on the internal edges tends to zero. For a direct boundary proof first discard $q<\eta$ from $A^T$. Its expected per-site squared norm in each color is at most $2\int_{q<\eta}J(p)\,d^3p/(2\pi)^3$. The remaining field has the form $d_s^* B_\eta$ for a stationary square-integrable spatial face array $B_\eta$: apply the spatial curl $d_s$ to this high-frequency field and divide its symbol by $q^2$ on $q\ge\eta$. On the transverse space $d_s^*d_s=q^2I$. Keep $B_\eta$ only on internal plaquettes and apply the box curl adjoint. The resulting vector belongs to $\operatorname{ran}P_b$ because the curl kills gradients. It equals the unrestricted high-frequency field on every edge more than one cell from the boundary. The $O(b^2)$ remaining edges have a uniformly bounded mean squared error at fixed $\eta$ by the finite variance of $B_\eta$ and the fixed number of faces incident on an edge. Best approximation by $P_b$, first sending $b\to\infty$ and then $\eta\downarrow0$, proves the assertion without a boundedness assumption on $J$.

The spatial empirical second moments of $A^T$ converge in $L^2$ to their means. Each covariance is a Fourier coefficient of an integrable matrix and tends to zero at large separation. Wick's identity gives the same decay for the covariance of each quadratic monomial. In its box-average variance the fraction of vertex pairs within any fixed distance is $O(b^{-3})$; the remaining contribution tends to zero by that decay and then increasing the distance. Discarding boundary edges does not affect the limits. The mean-square projection comparison and Cauchy–Schwarz transfer these quadratic averages to $P_b A$ in $L^1$. For original orthonormal Pauli color labels $i,j$,

$$
 b^{-3}\sum_{e\;\mathrm{internal\ edges}}(P_b A)_e^i(P_b A)_{e,j}
     \longrightarrow 2G_4(0)\,\delta^i{}_j \quad\text{in }L^1,
$$

where the lower component uses the Pauli metric. The trace over the three colors is $6G_4(0)$. Thus (2) converges to $2[6G_4(0)-2G_4(0)]I=8G_4(0)I$ in mean norm. The fixed-box convergence in distribution followed by this limit proves (1) by the closed-set bound with threshold $a_0$. The order of limits controls a spatially rooted Neumann cube. A simultaneous bound on the worst cube of a growing torus or a mass interval for the temporal transfer requires additional probability estimates.
