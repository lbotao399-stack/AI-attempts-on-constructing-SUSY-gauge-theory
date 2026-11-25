# Review of the all-mass spatial comparison for canonical sources

In the [spatial comparison](critical_mass_canonical_spatial_pressure.md), the real spin-scalar form $S=W+m+dP/2$ satisfies
$$
 S-(1-\epsilon)W\ge m+\epsilon W_{\rm sp}+dP/2
       \ge m+\min(\epsilon d,d/2)\ge u ,
 \qquad d=4u/\epsilon,\quad u=|m|+\beta^{-1}.
$$
The middle inequality is functional calculus on each spatial slice. Let $J$ include $\operatorname{ran}P$ and use $E=[\sqrt d\,J,S^{1/2},S^{1/2}]$. Then $EE^*=2\operatorname{Re}(D_m+dP)$, so $I-E^*(D_m+dP)^{-1}E$ is an isometry by the contraction identity. To recover an arbitrary bordered minor, inject each source column $f$ as $S^{-1/2}f$ into its corresponding input or output copy. Hadamard's exterior-product inequality bounds the absolute cross-determinant by all the input and output norms, including unit costs for the common orthonormal $J$ rows. Complex conjugation and charge conjugation preserve these row costs since $S$ is real and spin independent. The Pfaffian square root therefore gives one cost per inserted row, including nonorthogonal and coincident rows.

For the scalar periodic torus the integrated diagonal heat tail after $T\ge1$ is at most $C/T+C/(Vu)$ from $C[(1+t)^{-2}+V^{-1}]e^{-tu/(1-\epsilon)}$. The adjoint transports and the thermal seam have norm one, so the scalar comparison applies at each canonical coordinate. The row costs are eventually at most $h$ and the direct-sum lift rank is bounded by $CN(1+N^3d^{3/2})$. The complementary Fock occupation comparison costs $O(d)$ times this rank also when $m>0$ since $1+m$ stays bounded below. At fixed terminal side the pinned comparison has rank increment at most $12M^4$ and inverse norm at most $u^{-1}$ before the pin. Taking the determinant square root gives $(1+p/u)^{6M^4}$. The last normalized kernel oscillation compares the endpoint numerator to the unconditional positive integral and all earlier kernels integrate to one. These checks give the claimed bound relative to the original, unconditioned signed thermal partition.
