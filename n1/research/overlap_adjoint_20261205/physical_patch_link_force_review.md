# Single-link logarithmic Pfaffian derivative on physical smooth patches

Issue #305, C14. Independent derivation. Let $U$ range over the product of link balls of radius $c/N$ around the true edge transports of a fixed smooth connection on the unit thermal four-torus. Include smooth connections on nontrivial bundles. For each of the three masses $m=1/N,\sqrt2/N,\sqrt3/N$, and any one link direction with induced adjoint-generator norm at most one,
$$
 \left|\nabla_e\log\operatorname{Pf}(CD_m(U))\right|\le C/N .
$$
The constant depends on the fixed smooth connection and $c$, and is uniform in the link, direction, cutoff, field in the product patch, and choice among these masses. The claim is for sufficiently large $N$. The marked derivative is a real physical link derivative and $D_m=m+(1-m)D$ with the original half-normalized overlap. [Operator and tangent conventions](marked_locality.md)

### Local comparison with the free thermal operator

For any marked edge choose a smooth trivializing chart containing a ball of fixed physical radius around its midpoint. A finite atlas with smaller covering charts makes the radius and the local connection bounds uniform. In this frame every represented color link within the ball differs from identity by at most $C/N$, including the arbitrary prescribed perturbations, because unitary changes of endpoint frames preserve the displacement norm. The thermal boundary sign is the same in both spin spaces. Let $\chi$ map the free thermal lattice space into the physical space by this local identification times a real smooth cutoff, equal to one around the edge and supported in the ball with a buffer. Its norm is at most one and neighboring cutoff values differ by at most $C/N$. For the Hermitian Wilson kernel $H$ and its free value $H_0$, the finite stencil gives
$$
 \|H\chi-\chi H_0\|\le C/N .
$$
Indeed each of the eight displaced shifts incurs one cutoff difference and one link error on the buffered support. The center's face displacement is bounded by $C/N^2$, the perturbed displacement by $C'/N$, so all fields are eventually within the common Wilson gap. [Local frame construction](smooth_thermal_singular_values.md)

Take a fixed contour a positive distance from the Wilson spectrum surrounding its positive band and excluding its negative band. For $R=(z-H)^{-1}$ and $R_0=(z-H_0)^{-1}$, the resolvent identity gives
$$
 R\chi-\chi R_0= R(H\chi-\chi H_0)R_0 .
$$
This is bounded by $C/N$ uniformly on the contour, also at conjugate parameters for the adjoint resolvents. The spectral sign is twice the positive spectral projection minus identity. Integration and the commutation of the cutoff identification with chirality consequently give, for $L=D_m(U)$ and $L_0=D_m(1)$,
$$
 \|L\chi-\chi L_0\|+\|L^*\chi-\chi L_0^*\|\le C/N .
$$
Each full inverse, including the adjoint inverse, has norm at most $1/m\le N$ by the exact mass formula. [Mass singular values](spectral_mass.md)

### A uniformly bounded inverse on the inserted columns

Let $u,v$ be unit coordinate vectors among the spin and color coordinates on either endpoint of the marked edge, and $u_0,v_0$ their flat representatives. In particular $u=\chi u_0$, $\chi^*u=u_0$, and the same holds for $v$. Put $x=R^*u$, $y=\mathrm{chir}\,Rv$, with free counterparts $x_0,y_0$. The two resolvent estimates and their adjoints give
$$
 \|x-\chi x_0\|+\|\chi^*x-x_0\|+\|y-\chi y_0\|\le C/N .
$$
For the middle estimate use the adjoint of $R\chi-\chi R_0$ applied to $u$. Thus no tail estimate on a physical inverse is required.

In free Fourier coordinates, each site coordinate vector has Fourier amplitude of norm $N^{-2}$ on each allowed thermal momentum. The contour multiplier $R_0$ has uniformly bounded matrix norm at every momentum. Near momentum zero the least singular value of the free $D$ is bounded below by a fixed multiple of momentum distance to zero. Away from zero it stays strictly positive by the free symbol. The exact massive relation then shows that
$$
 \|L_0^{-1}y_0\|+\|(L_0^*)^{-1}x_0\|\le C .
$$
Indeed the square of either norm is bounded by $C N^{-4}$ times the sum of $(m^2+\operatorname{dist}(q,0)^2)^{-1}$ over thermal grid momenta $q$ in the Brillouin torus, with a fixed choice of distance. The band of radius $1/N$ contributes at most $CN^{-2}$. On shell $2^j/N\le\operatorname{dist}(q,0)<2^{j+1}/N$ there are at most $C2^{4j}$ modes, so the shell contribution is at most $CN^{-2}2^{2j}$. Summing to the diameter of the torus gives a constant. This uses only the bounded matrix norm of the free resolvent multiplier, without any commutation with $L_0$. [Free thermal symbol](thermal_resonance_source_moments.md)

Writing $E=L\chi-\chi L_0$, the exact identity
$$
 L^{-1}y=\chi L_0^{-1}y_0+L^{-1}
       (y-\chi y_0-E L_0^{-1}y_0)
$$
bounds $\|L^{-1}y\|$ by $C$: the residual has norm at most $C/N$. Applying the adjoint version to $x$ bounds $\|(L^*)^{-1}x\|$ by $C$. Pairing the displayed identity with $x$ now retains the extra power of $1/N$:
$$
 \begin{aligned}
 \big|\langle x,L^{-1}y\rangle-\langle x_0,L_0^{-1}y_0\rangle\big|
 &\le\|\chi^*x-x_0\|\,\|L_0^{-1}y_0\|\\
 &\quad+\|(L^*)^{-1}x\|\,
       (\|y-\chi y_0\|+\|E\|\,\|L_0^{-1}y_0\|)\le C/N .
 \end{aligned}
$$

### Marked trace and cancellation

Differentiation of the positive spectral projection and of the positive Pfaffian gives
$$
 \nabla_e\log p_m
 =\frac{1-m}{2}\operatorname{Re}\frac{1}{2\pi i}
   \oint\operatorname{Tr}\big[(\nabla_eH)R L^{-1}\mathrm{chir}\,R\big]\,dz .
$$
Here $D=(1+\mathrm{chir}\,\operatorname{sign}H)/2$, so the factor two from the sign projection cancels the overlap factor $1/2$ before the logarithmic Pfaffian derivative. The marked Wilson derivative acts only between the two endpoint fibers. Its trace norm is bounded by eight, and its difference from the flat marked derivative in the same unit Lie-algebra direction has trace norm at most $C/N$: each forward or backward marked hopping block changes by at most $C/N$ on these fixed-dimensional fibers. The preceding matrix-element bound compares the endpoint compressions of $R L^{-1}\mathrm{chir}\, R$ and its flat counterpart with operator norm error at most $C/N$ (there are 24 endpoint coordinates). The free compression is bounded. Consequently the integrand differs from the flat integrand by at most $C/N$ over a fixed contour. [Marked Wilson stencil](marked_locality.md)

At identity links global constant color transformations fix the background and conjugate the generator on the marked bond. The flat derivative is therefore an adjoint-invariant real linear functional on $\mathfrak{su}(2)$. It vanishes because this Lie algebra is spanned by commutators. Subtracting that zero and integrating proves the stated estimate. The proof uses the norm bound on the massive inverse at all fields, so physical massless zero modes at the patch center do not affect the result.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
