# A smooth unit-charge configuration with exactly four thermal adjoint zero modes

Issue #305, C14, input main `e05c189cb8ded6481b8436b9335dc703c5a62e45`. Li Botao (operator), OpenAI Codex (derivation). On the original unit thermal torus there is a smooth $SU(2)$ connection of absolute second Chern number one whose adjoint Dirac kernel has precisely four complex dimensions, all of one chirality. The massless half-normalized overlap on its true edge transports has exactly four such zero modes for all sufficiently fine even periods. Its fifth singular value multiplied by $2N$ has a strictly positive limit.

### Clutching and curvature

Choose an embedded Euclidean ball of radius $2R<1/4$. In oriented Euclidean coordinates centered there, identify the displacement with a quaternion $x$, let $r=|x|$, and let $g=x/r$ be the unit quaternion. With $\rho>0$ fixed temporarily, take the regular BPST potential on the inner ball
$$
 A_{\rm in}=\frac{r^2}{r^2+\rho^2}g^{-1}dg.
$$
The numerator $r^2g^{-1}dg=\operatorname{Im}(\bar x\,dx)$ is smooth at zero. In the other trivialization the same connection is $A_{\rm out}=-\rho^2(dg)g^{-1}/(r^2+\rho^2)$. Indeed $A_{\rm out}=gA_{\rm in}g^{-1}-(dg)g^{-1}$. Multiply the latter potential by a smooth radial cutoff equal to one through $r=R$, zero before $2R$, with the transition between the two frames in the unmodified annulus. Continue by zero on the exterior. The clutching map on each boundary three-sphere is the identity map of unit quaternions, of degree one. Thus $|\int c_2|=1$.

For the inner potential write $f=r^2/(r^2+\rho^2)$ and $\omega=g^{-1}dg$. The curvature is $f' dr\wedge\omega+(f^2-f)\omega\wedge\omega$ by the Maurer–Cartan equation. In the three unit imaginary quaternion directions the forms of $\omega$ are an orthonormal coframe on the unit three-sphere, and the imaginary quaternion product gives coefficient two on complementary tangential planes. Since $rf'=2f(1-f)$, all curvature components have the same duality. On the fixed transition annulus, $|A_{\rm out}|+|dA_{\rm out}|\le C_R\rho^2$ for $0<\rho\le R$. For the cutoff $\chi$, the curvature equals $\chi F+d\chi\wedge A_{\rm out}+(\chi^2-\chi)A_{\rm out}\wedge A_{\rm out}$. Consequently the component of the opposite duality has global supremum at most $C_R'\rho^2$, also in the adjoint with a fixed representation factor.

### Thermal coercivity

Choose a cylinder consisting of one open spatial cube disjoint from the spatial projection of the ball, times the full time circle. Denote its four-volume by $s>0$. There the connection vanishes and the spinors are antiperiodic in time. For any smooth adjoint spinor $v$ the temporal Fourier bound on this cylinder is $\|v\|_{2,\rm cyl}\le\pi^{-1}\|\nabla_Av\|_2$. The periodic scalar $|v|$ differs in $L^2$ from its mean by at most $(2\pi)^{-1}\|\nabla_Av\|_2$ by scalar Poincaré and the Kato inequality. Hence the mean times $\sqrt{s}$ is bounded by $3\|\nabla_Av\|_2/(2\pi)$. On the unit torus this proves
$$
 \|v\|_2\le\frac{1+3/\sqrt{s}}{2\pi}\|\nabla_Av\|_2
$$
independently of $\rho$. In the Weyl chirality seeing only the small curvature component, the flat Weitzenböck identity for the square gives
$$
 \|\gamma^\mu\nabla_\mu v\|_2^2\ge
 \|\nabla_Av\|_2^2-C_R''\rho^2\|v\|_2^2 .
$$
Indeed the spin commutators restricted to that chirality contract only that duality component, with a finite-dimensional Clifford constant. Choose $\rho$ so the right side is at least half the squared covariant gradient. There are no zero modes of this chirality. For the adjoint bundle the complex Chern roots are $0,2z,-2z$ if the formal fundamental roots are $z,-z$. Its degree-four Chern character equals $4z^2=-4c_2$. The flat tangent bundle and flat thermal line give no further index term. The index thus has absolute value four, and the entire continuum kernel has that dimension with the other chirality. The [smooth overlap spectral comparison](smooth_thermal_singular_values.md) and [original index matching](smooth_index_bridge.md) prove the finite-lattice claims. Reversing one spatial coordinate exchanges the chiralities and the sign of the topological charge.
