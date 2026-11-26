# A cutoff-independent spatial gauge tuning in the signed Majorana measure

At fixed physical period use the funded October $SU(2)$ cubic lattice of side $N$ and bare stiffness $\beta$ multiplying $1-\operatorname{tr}_{\mathbf2}(U_P)/2$. Keep the temporal stiffness at $\beta$. Give all spatial plaquettes of orientation $ij\in\{12,13,23\}$ the stiffness $\beta\lambda_{ij}$. The added adjoint Wilson–Majorana field has the original thermal normalization and any bare mass $m_N\to0$. For each orientation let $E_{ij}$ be its sum of plaquette defects in one spatial slice of volume $V_s=N^3$.

Prescribe three scaled means $y_{ij}$ by $\beta\langle E_{ij}\rangle/V_s=y_{ij}$. If their Euclidean distance from $(3/4,3/4,3/4)$ is less than $1/16$, the equations have a unique solution $\lambda_N$ with Euclidean distance less than $1/2$ from $(1,1,1)$ for every sufficiently large cutoff. The solutions converge to a real-analytic limit. Convergence is uniform on compact subsets of the stated target ball and over any bare mass window $|m|\le\delta_N\to0$. The limiting inverse is Lipschitz with constant $8$ there. [October coupling and lattice](selected_lattice_curvature.md) · [Exact finite interacting inverse](static_plaquette_response.md)

**Limiting pressure.** Write $V=N^4$ and $Z_{m_N}(\lambda)$ for the oriented partition. A vector argument $1$ means that all multipliers are one. Put $p_N(\lambda)=V^{-1}\log[Z_{m_N}(\lambda)/Z_{m_N}(1)]$. It is convex in the spatial multipliers by the positive transfer, and

$$
-\frac{\partial p_N}{\partial\lambda_{ij}}
=\frac{\beta}{V_s}\langle E_{ij}\rangle.
$$

On compact subsets of the positive spatial octant the fermionic additive pressure cancels in this difference. The signed mass comparison applies for every $m_N\to0$ at these orientation-dependent positive multipliers. Its hypotheses $\beta\to\infty$, $N\ge2\lceil(\log\beta)^2\rceil$ follow from the October fixed-period law $\beta/\log N\to11/(3\pi^2)$. [Signed pressure](../wilson/signed_window/physical_pfaffian_mass_pressure.md)

In one color let $\Pi(k)$ be the Fourier projection onto exact plaquette two-cochains at momentum $k$ on the four-dimensional lattice. At nonzero momentum it projects onto the three-dimensional image of exterior multiplication by the lattice derivative with components $e^{ik_\alpha}-1$. Let $\Lambda$ multiply the three spatial plane coordinates by $\lambda_{ij}$ and the three temporal planes by one. The pure box pressure formula gives

$$
p_N(\lambda)\longrightarrow p(\lambda)
=-\frac32\int_{[-\pi,\pi]^4}
  \log\det_{\operatorname{ran}\Pi(k)}\!\big(\Pi(k)\Lambda\Pi(k)\big)
  \,\frac{d^4k}{(2\pi)^4}.
$$

Indeed, for the internal curl matrix $d$ of a tree-fixed open box, $d(d^*d)^{-1/2}$ is an isometry onto its curl image. The determinant from the pressure calculation is therefore the determinant of $I+P(\Lambda-I)P$ on the ambient face space, with $P$ the box curl projection. Take the direct sum of these projections on the torus, extending by zero on crossing faces. Its difference from the periodic curl projection has rank at most a constant times $V/\lceil(\log\beta)^2\rceil$ by restriction and extension of potentials. The two determinant matrices differ by rank at most twice that bound, since $PDP-QDQ=(P-Q)DP+QD(P-Q)$ for $D=\Lambda-I$ and the two projections $P,Q$. Their spectra lie in a common compact subinterval of $(0,\infty)$. Interlacing bounds the log determinant difference by the rank times the logarithm of the ratio of these two spectral endpoints. Division by $V$ removes the difference. Fourier transformation of the periodic determinant gives the stated Riemann integral. The projection is bounded and continuous away from the single zero momentum, whose finite-volume summand vanishes. [Open-box determinant](../wilson/signed_window/pure_su2_pressure_ratio.md) · [Projection rank argument](../wilson/signed_window/signed_spatial_curvature_law.md)

The pressure $p$ is real analytic inside the positive octant. On each compact subset the compressed matrices have a uniform positive lower eigenvalue. Expanding the logarithm about any such matrix by its convergent trace series gives a common positive radius for parameter increments. Convexity now gives $\nabla p_N\to\nabla p$ locally uniformly. For clarity, pointwise convergence of finite convex functions to finite $p$ on the open octant gives locally uniform convergence of values: values at the vertices of an enclosing box give an upper bound; comparison across its center gives a local lower bound, and secants on a smaller box give a common Lipschitz bound. At each point of an interior compact set sandwich each partial derivative by the two coordinate secants at displacements $\pm t$. First pass to the limit uniformly for fixed $t$, then let $t$ decrease to zero using uniform continuity of $\nabla p$ there. The same proof along every sequence of masses in $[-\delta_N,\delta_N]$ gives uniformity over the window.

**Hessian at unit multipliers.** For a real spatial perturbation vector $u$, write $D$ for the diagonal matrix with these three entries on spatial planes and zero on temporal planes. With $A=\Pi\Lambda\Pi$ restricted to its image,

$$
D^2 p(\lambda)[u,u]=\frac32\int_{[-\pi,\pi]^4}
 \big\|A^{-1/2}\Pi D\Pi A^{-1/2}\big\|_{\rm HS}^2\,\frac{d^4k}{(2\pi)^4}.
$$

In this formula $D^2p$ is the second derivative and the Hilbert–Schmidt norm is on the curl image. Write $s_\alpha=|e^{ik_\alpha}-1|^2$ and $S$ for their sum over the four lattice axes. Under normalized momentum measure put $a=\int s_1^2/S^2$ and $b=\int s_1s_2/S^2$. Permutation symmetry and the integral of $(s_1-s_2)^2/S^2$ give

$$
4a+12b=1,\qquad a\ge b,\qquad 0\le b\le\frac1{16}.
$$

At $\lambda=1$, the first derivative in one spatial plane is $-(3/2)\int(s_i+s_j)/S=-3/4$. The diagonal entries of the Hessian are $(3/2)\int(s_i+s_j)^2/S^2=(3/2)(1/2-4b)$. Distinct spatial planes share one axis. The squared modulus of their projection entry is $s_i s_j/S^2$ for the two unshared axes, giving the off-diagonal entry $3b/2$. Thus the smallest eigenvalue is $(3/2)(1/2-5b)\ge9/32$. On the closed half-unit ball about $(1,1,1)$, $\|A\|\le3/2$. Multiplying on the left and right by $A^{1/2}$ bounds the unweighted Hilbert–Schmidt norm by $\|A\|$ times the weighted norm. Consequently

$$
D^2p(\lambda)[u,u]\ge \frac{9}{32}\left(\frac23\right)^2 |u|^2=\frac18|u|^2.
$$

**Inversion.** At the boundary of this ball, let $d=\lambda-(1,1,1)$. Integrating the Hessian along the radius gives

$$
d\cdot(\nabla p(\lambda)+y)
\ge |d|\left(\frac{|d|}{8}-|y-(3/4,3/4,3/4)|\right)>0.
$$

The minimum of $p(\lambda)+y\cdot\lambda$ on the ball is interior and unique. Strong convexity gives the inverse Lipschitz bound $8$, and the analytic implicit function theorem gives its analyticity. The strict boundary inequality holds uniformly for targets in any compact subset of the open target ball. Local uniform convergence of the gradients gives the same strict outward derivative for $p_N$ at large cutoff. Thus its unique minimum is also interior. For the limiting solution $\lambda(y)$, integration of the limiting Hessian between the two solutions yields

$$
|\lambda_N(y)-\lambda(y)|\le8\sup_{|\lambda-(1,1,1)|\le1/2}
                 |\nabla p_N(\lambda)-\nabla p(\lambda)|.
$$

The supremum tends to zero uniformly over the stated mass window. The pressure limit, source normalization and tuned stiffnesses are all on the same physical gauge–Majorana measure. This tunes three microscopic spatial gauge means while the temporal coupling follows its October trajectory. The independent soft gluino mass condition still requires a Ward observable. [Independent review](funded_spatial_tuning_review.md)
