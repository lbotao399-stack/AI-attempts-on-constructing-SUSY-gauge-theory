# R100 candidate: actual normalized spatial packets of the full Wilson–Majorana mass at moving soft momentum

D06 Issue #300 / PR #303; Renko6626, native Dot Astra r99_actual_low, profile independently derived by Dot root. No Codex. Proposed next-round theorem; independent review needed. Input R99 full_mass_candidate.md Git 39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d, SHA256 53ba08c3d603847f283a2d9e272594b6c2d01ea6e9d1cbcac7436b6e3dda595d and its pins R78, R90, R92, R93, R96. Same strict subpole strip and original genuine positive transfer of the signed all-AP Wilson–Majorana hierarchy; uniform over mass sequences. Do not assume fundamental inverse locality or a free many-body Hamiltonian.

## 1. Actual packet and physical two-time comparison

Let epsilon=beta^-1/2, g=g_N→0 with g³/epsilon→infty. Fix K in R³ and choose real R→infty slowly with R³ epsilon/g³→0, for example R=(g³/epsilon)^(1/6). Set L=ceil(R/g); L and g^-1 grow at most as fixed powers of beta and L≪N. Inside a nonwrapping cube D_L of L³ sites take f(y)=L^-3/2 exp(igK·y) 1_{D_L}. This has actual counting l² norm one, l¹ norm L^1.5, even though wave vector gK need not be on a torus grid. Define A_f by linearity from actual site mass tangents after individually subtracting their thermal one-point means; thus A_conj(f)=A_f^*. Complex notation is the polarization of two real onsite source profiles and is never a probability law at complex mass. R90 gives ||A_y||<=C from rank six and bounded B^-1; hence ||A_f||<=C L^1.5. (Solve no equal-time jet here.) Actual C_f(t)=Tr X^(N-t) A_f^* X^t A_f/Z has a nonnegative thermal spectral expansion. Its distinct-slice kernel in the spatial variables is obtained by the original signed mass jets and centering, by multilinearity.

For ANY pair of spatial sites y,z on slices separated by 1<=t<=N/2, R99 (1)–(4) work with the source column's own root, and with its row at the arbitrary spacetime offset. The reverse block is determined by gamma5 hermiticity in exactly the same gauge. Thus error versus the finite-m finite-AP free crossing is uniformly <=C[epsilon(1+t)^-3+epsilon²]+sp. For t=N/2 the free crossing itself is <=C N^-6 by R93. For t of order 1/g the finite free block differs from its massless infinite-lattice value by <=C[beta^-1+(1+t+L)/N] uniformly on the packet: free resolvent identity and the 4D AP quadrature estimate R99 §2, with the derivative of the phase now bounded by t+3L, and no winding within the spatial packet footprint. Choose one common AP lift/chart for the packet; scalar traced products cancel any seam signs. R93 controlled finite block is O((1+t)^-3) for all these pairs; expand the product of blocks after the replacement. With delta=beta^-1+(1+t+L)/N the aggregate resulting error is bounded by
    C L³[(epsilon+delta)(1+t)^-3+epsilon²+delta²]+sp .
Here L³=(sum|f|)² exactly. Thus for t=floor(u/g) or ceil(u/g), fixed u>0, the error is o(g³): the epsilon terms after division are O(R³epsilon/g³ + R³epsilon²/g⁶), and delta=O(epsilon²)+superpolynomial. At the midpoint, without making a continuum replacement, C_f(N/2)=O(L³[beta^-1+N^-6])+sp=o(g³).

Define mu_f^+ by placing p_i |(A_f)_ji|² at h=log(lambda_i/lambda_j)>=0 (include all ordered equal-energy pairs once; p_i=lambda_i^N/Z). The discarded reverse part of C_f(t) is at most C_conj(f)(N/2)=C_f(N/2), since after exchanging i,j the strictly reversed weights use the adjoint and r^(N-t)<=r^(N/2); midpoint equality is trace cyclicity. Thus this approximation controls the true local packet's forward mass, not an auxiliary transfer or a termwise signed representation.

## 2. Free limit at a moving spatial momentum

Use normalized Brillouin measure dp/(2pi)^3, notation b,E,c,d from R99 §2, v(p)=(sin p_j)_j/(2b sinh E). After time transform the infinite block at t>0 and spatial momentum p is exp(-tE)[c+gamma0 d−i gamma_vec·v]. At -t reverse only the gamma0 term. In the crossing trace, weights are
    W(p,q)=6[d(p)d(q)+v(p)·v(q)−c(p)c(q)],      k=p−q mod 2pi.
Pointwise W>=0, because |v|²+c²=d² and (v,c)·(v',-c')>=-dd'. All weights uniformly bounded (redefine on the measure-zero origin). At fixed k the free crossing is
    J_t(k)=int W(p,p−k) exp[-t(E(p)+E(p−k))] dp/(2pi)^3 .
Symmetry k↔−k makes harmless the orientation chosen for the Fourier phase. E is smooth away from zero, E(p)≥c_dist dist(p,0), E(p)=|p|+O(|p|³), v(p)=p/(2|p|)+O(|p|²), c(p)=O(|p|³), d→1/2. Hence 0<=J_t(k)<=C(1+t)^-3 uniformly in k. For t=floor(u/g) (or ceiling), whenever k/g→K in the local chart,
    g^-3 J_t(k) -> (3/2)/(2pi)^3 int [1+n·m] exp[-u(|s|+|s−K|)] ds ,
    n=s/|s|,  m=(s−K)/|s−K| .                                                (1)
Rescale p=gs on a centered Brillouin chart extended by zero. The Boltzmann penalty in E(p) alone gives C exp(-c_u|s|), integrable independently of k. Pointwise convergence holds outside s=0,K; no directional value at those points needed.

The actual packet in the infinite comparator has Fourier spectral density the product of 3 Fejér kernels centered at gK, with total normalized integral one. For every fixed eta>0, its mass outside torus distance eta g about its center is <=C/(eta Lg): each one-dimensional kernel has tail <=C/(L theta²) on the centered circle. Thus k/g→K in probability in that chart. The bound g^-3 J_t(k)<=C_u and the sequential convergence in (1) (uniform on shrinking neighborhoods) justify averaging (1) over the kernel. This is comparison to an infinite continuous free Fourier integral of the finite-support packet; no Riemann quadrature at a moving spectral threshold, or assumption of pointwise convergence of a finite-torus momentum density.

## 3. Recover a sharp actual energy threshold

Combine (1) with §1 and floor/ceiling monotonicity of the genuine forward Laplace transform to get a limit for every fixed u>0, after multiplication by g^-3. It is the transform of the positive measure
    (3/2)/(2pi)^3 (1+n·m) ds  pushed by x=|s|+|s−K|.
As in R99 §3, push g^-3 exp(-h/g) mu_f^+(dh) by r=exp(-h/g) to [0,1]; the limits at u=n+1 prove convergence of every nonnegative integer moment (including total mass), and polynomial approximation gives weak convergence. Untilting on [exp(-1),1] is bounded. The level x=1 has volume zero, including the degenerate segment if |K|=1, and no point mass at x=0. Thus the actual normalized packet's limit is
    lim mu_f^+([0,g])/g³ = (1−3k²+2k³)/(16pi²) for 0<=k=|K|<=1,
                           0 for k>=1.                                       (2)
Indeed write r=|s|, q=|s−K|; for k>0 axial azimuth gives ds=2pi rq/k drdq. Since n·m=(r²+q²−k²)/(2rq), x=r+q, y=r−q, the integral of (1+n·m) on x<=1 is pi/(2k) times the integral of x²−k² on k<=x<=1, -k<=y<=k. This is pi[1/3−k²+2k³/3]. At k=0 directly twice the volume of radius 1/2 gives pi/3. The nonnegative polynomial is (1−k)^2(1+2k). Integrating the profile over d³K/(2pi)^3 returns the local coefficient 1/(480pi^4) from R99.

This proves neither an exact individual full-volume Fourier mode bound nor the physical g~a target. The packet contains many wavelengths when k!=0 and is spatially coherent over L=R/g, not a microscopic fixed test, but still occupies a vanishing fraction of the spatial lattice. Extrapolating either L to N or g down to a invalidates the explicit error budget. No tuned mass, H3, score, G or route conclusion.
