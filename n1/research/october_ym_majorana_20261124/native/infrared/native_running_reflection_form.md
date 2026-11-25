# A strictly negative native reflected form on physical logarithmic running

Use the periodic massless vacuum of either original native action with unit plaquette stabilizer, $g^2=1/\beta=K/\log N$, and $6\mid N$. Fix a sufficiently small hard admissibility threshold for the weighted plaquette coercivity estimate of the [native moment theorem](native_microscopic_curvature_moments.md). Take the finite spatial weight and paths of [the compact reflection calculation, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a653ce4d07aa0460e0c5a172e780ac75ce9a908/n1/research/compact_reflection/README.md). At time $t$ let $B_w(t),E_w(t)$ be its two transported plaquette sums. Both transform by the same adjoint rotation. The real, bounded, continuous, gauge-invariant local insertion

$$
 F=\frac{(B_w(2),E_w(2))}{\sqrt{|B_w(2)|\,|E_w(2)|}}
$$

has value zero if either factor vanishes. It uses only the fixed fine stencil on times $1,2,3$ and is independent of $N,g$. For both site and link reflection $\Theta$ there is a constant $\kappa_\Theta>0$ such that

$$
 \lim_{N\to\infty}\beta\,\langle (\Theta F)F\rangle_{g,0}
       =-\kappa_\Theta .                                                \tag{1}
$$

There is also a uniformly bounded smooth gauge insertion with strictly negative limiting reflected form without the prefactor in (1). Write $X=\sqrt\beta B_w(2)$ and $Y=\sqrt\beta E_w(2)$. Take

$$
 F_\beta=(X,Y)\exp[-(|X|^2+|Y|^2)/2],\qquad |F_\beta|\le e^{-1} .
$$

In the infinite lattice Gaussian at these fine offsets let $v_B,v_E$ be the respective single-color variances of $X,Y$, and $c_B,c_E$ their single-color reflected covariances. With $d=3$ for link reflection and $d=4$ for site reflection, these covariances use time separation $d$. Then

$$
 \lim_{N\to\infty}\langle(\Theta F_\beta) F_\beta\rangle_{g,0}
 =\frac{3 c_B c_E}{[(1+v_B)^2-c_B^2]^{5/2}[(1+v_E)^2-c_E^2]^{5/2}}<0 .  \tag{2}
$$

**Calculation.** The [actual logarithmic microscopic law](native_massless_microscopic_curvature.md) applies at the specified root, since the massless vacuum is translation invariant. Transport both reflected-site vectors to the common root along a fixed fine path. Unitary invariance of their inner product and norms preserves the exact finite-cutoff insertion. The four scaled vectors converge jointly to the Gaussian curls in that law. The Hessian and the paths linearized at the vacuum are those of the compact reflection calculation. Spatial reflection in axis three makes the magnetic rows odd and the electric rows even, so the two joint Gaussian pairs $(X,\Theta X)$ and $(Y,\Theta Y)$ are independent. The three color coordinates in each pair are independent with identical covariance. The spatial weight there has $c_B>0$ and $c_E<0$ for both time separations. Its existence uses the positive transverse magnetic response at small fixed spatial momentum and the [certified strictly negative temporal coefficients](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a653ce4d07aa0460e0c5a172e780ac75ce9a908/n1/research/compact_reflection/uniform_kernel.md).

For a Gaussian three-color pair $Z,Z'$ of single-coordinate variance $v$ and covariance $c$, Gaussian integration with weights $e^{-s|Z|^2-t|Z'|^2}$ gives

$$
 \mathbb E[Z^i Z'_j e^{-s|Z|^2-t|Z'|^2}]
   =\frac{\delta^i{}_j c}{[(1+2sv)(1+2tv)-4stc^2]^{5/2}} .             \tag{3}
$$

Here $i,j$ designate coordinates in any orthonormal Pauli frame and the lower coordinate of $Z'$ uses the supplied Pauli inner product. The Gaussian normalizing determinant supplies power $-3/2$ and the tilted off-diagonal covariance another inverse determinant. At $s=t=1/2$, independence of the two pairs and contraction over color give (2). The observable is bounded so joint weak convergence suffices.

For (1) the map $Z\mapsto Z/\sqrt{|Z|}$ is continuous at zero with value zero, and homogeneous of degree $1/2$. The product of the four transformed factors is bounded by one fourth the sum of the four ordinary scaled squared norms by arithmetic–geometric mean. These squares are uniformly integrable by the [native second-moment theorem](native_microscopic_curvature_moments.md), also for fixed finite linear sums of parallel-transported plaquettes. The Gaussian limit may therefore be taken in the expectation in (1). Integrate (3) against the positive measure $s^{-3/4}t^{-3/4}\,ds\,dt/\Gamma(1/4)^2$ to obtain the component covariance for $Z/\sqrt{|Z|}$ and its reflected partner. Its diagonal entries have the strict sign of $c$; absolute convergence follows from the finite Gaussian half powers by Fubini applied first with absolute values. Thus the contracted magnetic and electric products have strictly negative expectation as in (1).

Equation (1) excludes exact regulator reflection positivity on the actual logarithmic trajectory at sufficiently fine cutoffs using a single continuous bounded test. Equation (2) excludes a vanishing error uniform on the sup-norm unit ball of all such microscopic tests. The stencils lie at physical temporal distances of order $\ell/N$ from the reflection plane. Neither conclusion supplies the reflected-form limit for fixed positive physical supports in milestone B02.
