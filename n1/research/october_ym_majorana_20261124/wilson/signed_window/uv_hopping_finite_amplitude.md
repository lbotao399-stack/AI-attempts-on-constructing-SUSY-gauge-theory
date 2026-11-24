# Finite non-Abelian hopping backgrounds and the continuum zero-mode exception

Use the real smooth compactly supported connection $A$, the ordered external hopping links and the normalized signed integral of the [all-degree theorem](uv_hopping_nonabelian_source.md). Let $s$ be real. In a fixed larger box $\Omega\subset\mathbb R^4$ containing the support with a collar, compress the continuum free Euclidean inverse Dirac kernel to $\Omega$ by multiplication with its indicator on both sides. Denote it by $G_\Omega$; its kernel between distinct points is $\gamma_\mu (x-y)^\mu/(2\pi^2|x-y|^4)$. Write $\gamma\cdot\operatorname{ad} A$ for the multiplication operator from the Dirac matrices and the adjoint action of the connection components. Suppose
$$
                  I+s G_\Omega\,\gamma\cdot\operatorname{ad}A
                         \text{ is invertible}.                     \tag{1}
$$
This holds near $s=0$; its possible real exceptions form a discrete set with no finite accumulation point. It is equivalent to absence of a nonzero square-integrable zero mode of the massless Dirac operator with connection $sA$ on $\mathbb R^4$. Indeed a solution of the compact integral equation extends by the negative convolution of the compactly supported source with the whole-space free inverse, giving a function decaying as $|x|^{-3}$ outside a larger box and still square-integrable. Conversely any square-integrable Dirac solution has precisely this form: the difference is a free homogeneous square-integrable distribution, zero by its Fourier transform. The kernel is locally integrable and its restriction to a bounded box is bounded on $L^2$ by the Schur test.

There exists one stronger common $L_N\to\infty$, $L_N\le\sqrt N$, such that for every fixed $A$, real $s$ satisfying (1), $\rho>0$, and $R=R_N\to\infty$ with $R,\rho R\le L_N$, the **actual finite-amplitude** normalized source integrals at both scales are positive eventually, and
$$
 \Gamma_N(sA;\rho R)-\Gamma_N(sA;R)\longrightarrow
 \frac{\log\rho}{12\pi^2}
 \int_{\mathbb R^4}\sum_{\substack{\mu<\nu\\{\rm coordinate\ planes}}}
                -2\operatorname{tr}_{\mathbf2}(F_{\mu\nu}(sA)^2)\,d^4x .
 \tag{2}
$$
The logarithms here are the real logarithms of the two normalized integrals. This includes arbitrary sufficiently small finite backgrounds. The implication for this particular shrinking physical window does not assume that the source expansion of the original integrated theory has a radius uniform in the lattice size.

**Compact-operator convergence.** On $\Omega$ use the isometric embedding of the fine site arrays as functions constant on cells of volume $R^{-4}$, multiplying each component by $R^2$. Cells meeting the box can be included in a fixed larger box and the operators extended by zero there. Let $G_R$ be the free infinite Wilson inverse compressed to these sites, with color identity, and $V_R(s)=D[B(sA;R)]-D[I]$ the finite supported lattice hopping perturbation. All its affected sites and their neighbors are in the box. After the isometric embedding,
$$
           R^{-1}G_R\longrightarrow G_\Omega
                        \quad\text{in Schatten class }S_8.           \tag{3}
$$
For the proof recall $\|H\|_{S_p}^p=\operatorname{Tr}|H|^p$ for compact operators. The embedded kernel is $R^3G(x-y)$ in fine coordinates. Cut out the physical separations below $\varepsilon$. Off this region the kernels converge in Hilbert–Schmidt norm by (2) of the all-degree theorem and dominated convergence, including the sets of boundary cells. The removed kernel has operator norm bounded by $C(\varepsilon+R^{-1})$ by the row and column sums of $R^{-1}(1+|z|)^{-3}$. Its $S_6$ norm is bounded uniformly even with the cutoff: expand $\operatorname{Tr}(HH^*)^3$ and take the absolute values of its six factors. The cyclic long-edge estimate in that theorem bounds the sum by
$$
        C R^{-6} R^4\left(1+\sum_{2^j\le C_\Omega R}2^{2j}\right)
        \le C_\Omega.
$$
Here $j$ labels dyadic diameter shells of the six physical-array vertices. The continuum estimate follows with the same cycle integral; alternatively obtain it by lower semicontinuity on fixed annuli. Consequently $\|H\|_{S_8}\le\|H\|^{1/4}\|H\|_{S_6}^{3/4}$ makes the removed part arbitrarily small in $S_8$. This proves (3).

The bounded operators $R V_R(s)$ converge strongly together with their adjoints to $s\,\gamma\cdot\operatorname{ad}A$. Indeed the forward and reverse vertex coefficients multiplied by $R$ converge uniformly to $-s(I-\gamma_\mu)\operatorname{ad}A_\mu/2$ and $s(I+\gamma_\mu)\operatorname{ad}A_\mu/2$ in each direction; the step-function projections and the one-step shifts tend strongly to the identity on the support. The adjoint claims follow from the same two explicit shifts. These statements hold uniformly for $s$ on compact complex disks when tested on each fixed function. Finite-rank approximation to the compact left factor in (3), using strong convergence of adjoints on its finitely many coefficient rows, now gives
$$
 G_R V_R(s)\longrightarrow s G_\Omega\gamma\cdot\operatorname{ad}A
                                      \quad\text{in }S_8 .           \tag{4}
$$

For $H\in S_8$ the regularized determinant $\det_8(I+H)$ is the Fredholm determinant of
$$
          (I+H)\exp\!\left(\sum_{j=1}^7(-1)^jH^j/j\right).
$$
This operator differs from the identity by a trace-class operator: its power series starts at degree eight after subtracting the identity, and $\|H^8\|_1\le\|H\|_{S_8}^8$. The series converges continuously in trace norm on bounded $S_8$ sets by the same inequality and telescoping. Continuity of the Fredholm determinant under trace-norm convergence thus applies to (4), and the regularized determinants at $R$ and $\rho R$ have the same nonzero limit under (1). The compactness in (3) makes the possible exceptional amplitudes precisely negative reciprocals of nonzero real eigenvalues of the compact operator in (1), proving the claimed discreteness.

**Finite traces and Pfaffian sign.** For each finite $R$ the free normalized Majorana integral squares to $\det(I+G_R V_R(s))$ by the finite-dimensional perturbation determinant (or by positive massive thermodynamic limits of the finite-source identity). It is strictly positive for real $s$. To see the sign, a kernel of $I+G_RV_R(s)$ would extend to a null vector of the real unitary-link infinite-lattice Wilson operator by convolution with its finitely supported source, giving an $\ell^2$ vector by the $|z|^{-3}$ tail. The Hermitian part of that Wilson operator is the nonnegative sum of its squared covariant differences. A null vector must have constant pointwise norm on all neighboring sites, hence is zero in $\ell^2$. The nonvanishing free Pfaffian has positive sign by continuity from $s=0$. Thus the free logarithm is minus half the real logarithm of its determinant.

In that real logarithm separate the regularized determinant and the seven finite traces by the defining formula above. Equivalently take the logarithm of the absolute regularized determinant and real parts of the finite traces. The two regularized terms cancel in the scale limit by (4). In each of the seven ordinary traces expand the source holonomies in their original ordered powers of $s$. Terms of total source degree $n\le7$ collectively equal the Taylor terms through degree seven of the complete effective action: a cycle with more than seven vertices cannot have any such degree. The [all-degree theorem](uv_hopping_nonabelian_source.md) gives their scale change. The rest of each trace is $o(1)$ even for large fixed $|s|$. Indeed a vertex with $k$ inserted source components has coefficient norm at most $(C_A|s|/R)^k/k!$. A cycle with $l\le7$ vertices and total degree $n\ge8$ is bounded, after its base and relative-coordinate sums, by
$$
 (C_{A,s})^n R^{4-n}
          (1+\log R+R^{\max(l-4,0)}).
$$
Absorb the finite orientation factors and the number of compositions of $n$ in $C_{A,s}$. Summing these bounds for $n\ge8$ when $R>2 C_{A,s}$ gives $O_{A,s}((1+\log R)/R)$ or smaller. This proves (2) in the free microscopic lattice before returning to the physical signed integral.

**Uniform comparison for the original finite sources.** At fixed finite box there are finitely many independent coefficients in the **entire** original insertion polynomial for arbitrary deformed adjoint link matrices and their inverses, treated as independent variables about the identity. This follows by expanding the finite Berezin integral against the finitely supported hopping change: a source link couples only finitely many Grassmann coordinates, each used at most once. In the common rooted frame each coefficient is a finite sum of original complementary minors with bounded transport factors; the microscopic signed convergence proves its limit is the matching entire free normalized insertion polynomial. A fixed box therefore admits uniform convergence on the polydisk where the matrix entries of every source link and inverse have moduli at most two. With box $[-j^2,j^2]^4$, demand an absolute error less than $e^{-j^{10}}$ for this complete finite polynomial by enlarging $N_j\ge j^2$ before taking its inverse threshold $L_N$. This construction is independent of the continuum profile. Real SU(2) adjoint source links and inverses are orthogonal and lie in the indicated polydisk.

For $R$ large and a real $s$ satisfying (1), (4) bounds the free regularized determinant away from zero. Each of the seven free trace magnitudes is at most $C_{A,s} R^4$, since $\|G_R\|\le C_\Omega R$, $\|V_R(s)\|\le C_{A,s}/R$, and the matrix has rank at most $C_\Omega R^4$. Hence the positive free normalized Pfaffian exceeds $\exp(-C_{A,s}(1+R^4))$. The stronger box comparison, with $R,\rho R\le j=L_N$, therefore yields positive original normalized signed integrals at both scales and a logarithmic difference $o(1)$ from the free values. This proves (2).
