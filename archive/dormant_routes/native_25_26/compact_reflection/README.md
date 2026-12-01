# Local gauge observables with negative reflected expectation

Use the native four-corner action on the square periodic $N^4$ lattice, $6\mid N$, at zero center flux, zero theta angles and exactly zero gluino mass. Write $\langle\cdot\rangle_g$ for the normalized integral at bare coupling $g>0$. It includes the fundamental Haar integral and the full reconstructed adjoint Majorana weight. Site time reflection sends $t$ to $-t$ and link time reflection sends $t$ to $1-t$. On real gauge observables $\Theta$ is pullback by the reflection, reversing an edge whenever its orientation reverses. Both calculations below also apply to the native based-plaquette action, by its own weak-coupling law and its common Hessian. [Compact law](../../weak_coupling_measure.md) · [Four-corner extension, §1](../../twisted_small_volume.md) · [Craig, Appendix A](https://arxiv.org/html/2610.09093v1#A1) · [Witten, §§2.2–2.3](https://arxiv.org/html/2611.05051v1#S2.SS2)

**Result.** There exists a real bounded gauge-invariant polynomial $F$ in link matrices and inverses, supported in a fixed contractible spatial box and on time slices $1,2,3$, such that for every sufficiently large compatible $N$ there is a $g_N>0$ for which both reflections satisfy

$$
\langle(\Theta F)F\rangle_g<0\qquad(0<g<g_N).
$$

The same $F$ works for both reflections, both actions and all these $N$. The proof also gives a distinct explicit test on the $12^4$ lattice. The supports are measured in lattice units. All coupling limits in the proof are at fixed $N$.

## 1. A polynomial in plaquettes

Write $P_{u,v}(x,t)=(U_{u,v}-U_{u,v}^{-1})/2$ for the skew holonomy of the plaquette starting in signed directions $u,v$ at spatial site $x$ and time $t$. Label time by $0$ and space by $1,2,3$. At each $t$ choose spatial paths from the origin to $x$, translated copies of the same paths on every slice. Parallel transport each plaquette to the origin along its path by conjugation. For a real spatial weight $w(x)$ sum the transported plaquettes with these weights. Denote the resulting sums by $B_w(t)$ and $E_w(t)$ when the plaquette combinations are, respectively,

$$
\tfrac12(P_{+2,+3}-P_{+2,-3}),\qquad P_{+0,+1}+P_{-0,+1}.
$$

In the source Pauli inner product set $F=(B_w(2),E_w(2))$. Both factors transform in the adjoint at the same root, so $F$ is gauge invariant. Its reflection is the same expression at the reflected central time: the temporal plaquettes interchange and the spatial paths stay in their own time slices. Only spatial edges on the three indicated slices and temporal edges between them occur. Every path followed by a plaquette and its inverse return path is contractible.

In a rooted central flat chart the links are $\exp(\sqrt g\,X_\mu+gY_\mu(x,t))$ up to flat seam signs. Here $X$ is a constant array with four Pauli rows. The transverse mean-zero array $Y$ has limiting centered Gaussian law of covariance $(H_g^\perp)^{-1}$ in the sum-over-sites metric. It is independent of $X$. With $Z_{\rm red}$ the integral of the reduced Majorana density, the probability law of $X$ is

$$
\frac{1}{Z_{\rm red}}\det(X^TX)
\exp\left(-\frac{N^4}{2}
\sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
|[X_\mu,X_\nu]|^2\right)\,\mathrm d^{12}X .
$$

This follows by division of the chart limits by the massless partition asymptotic. Its proof controls the nearly commuting tails and the regular flat strata. The corner average retains the quartic and transverse Hessian and bounds the based action divided by four. Each of the sixteen central orbits gives the same expectation. Flat seam signs disappear on plaquettes and in adjoint transport. [Chart, measure and tails, §§1–3](../../weak_coupling_measure.md) · [Periodic denominator](../../twisted_small_volume.md#1-the-single-flux-normalization)

On bounded $X,Y$, $g^{-1}P_{u,v}$ converges to the oriented edge sum of $Y$ around the face plus $[X_u,X_v]$, where $X_{-\mu}=-X_\mu$. This is the second-order product of the four edge exponentials. The transport tends to the identity in the adjoint. In $E_w$ the two brackets cancel. In $B_w$ the bracket is $[X_2,X_3]\sum_x w(x)$, where the sum is over its spatial sites.

These limits hold inside the normalized reflected expectation after division by $g^4$. Indeed the uniform plaquette coercivity gives $|F|+|\Theta F|\le C_w S_g$ for either action, by Cauchy–Schwarz and the unitary transports. At fixed $N$,

$$
\left\langle e^{S_g/(2g^2)}\right\rangle_g
=\frac{Z_0(\sqrt2g)}{Z_0(g)}\longrightarrow 2^{9N^4/2}.
$$

Thus $(S_g/g^2)^2$ is uniformly integrable as $g\downarrow0$ at fixed $N$. This justifies the limit even though the reduced law has an infinite moment for the squared norm of $X$. [Plaquette coercivity](../../plaquette_coercivity.md) · [Reduced integral](../../zero_mode_quantum.md)

## 2. Exact finite-volume sign

First take $w(x)=N^{-3}$ on every spatial site. The spatial curl in $g^{-1}B_w$ sums to zero, leaving $[X_2,X_3]$. In $g^{-1}E_w$ the spatial differences of the temporal link sum to zero. Its limit is $N^{-3/2}$ times the centered second time difference of $N^{-3/2}\sum_xY_1(x,t)$, the unit spatial Fourier row. A second time difference has multiplier $-x(k)$ for temporal momentum $k$, where $x(k)=2-2\cos k$. Write $H_1(k)$ for the transverse native Hessian on this axis, with the native unit stabilizer. For integer separation $d$ the single-color reflected covariance of the unit row after differencing is

$$
c_N(d)=\frac1N\sum_{\substack{j=0,\ldots,N-1\\\mathrm{temporal\ modes}}}
\cos(2\pi jd/N)\,\frac{x(2\pi j/N)^2}{H_1(2\pi j/N)},\qquad (x^2/H_1)(0)=0 .
$$

The periodized convolution in the action is taken on the covering lattice, so the discrete momenta sample the same symbol. Scaling $X$ by the inverse fourth root of the coefficient $N^4$ shows $Z_{\rm red}$ scales as $(N^4)^{-18/4}$ (twelve variables and a degree-six determinant). Differentiating under the integral is justified by the finite integral at half that coefficient. By permutation symmetry all six commutator norms have equal expectation, giving $\mathbb E|[X_2,X_3]|^2=3/(2N^4)$. Gaussian color covariance is the identity times its one-color value. Consequently

$$
\lim_{g\downarrow0}g^{-4}\langle(\Theta F)F\rangle_g
=\frac{3}{2N^7}\,c_N(d),\qquad
d=3\ \text{(link)},\quad d=4\ \text{(site)} .
$$

On $N=12$ the analytic bounds are $c_{12}(3)\le-29/612$ and $c_{12}(4)\le-1/240$. Independent rational enclosures give $c_N(3)<-1/20$ and $c_N(4)<-1/100$ on every compatible $N\ge12$. They also give both signs for the limiting integrals. [Temporal coefficients and exact bounds](uniform_kernel.md) · [Native reconstruction symbol, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123/native_free_covariance_audit.md)

## 3. A single test in a fixed spatial box

We now choose $w$ of finite support on the spatial covering lattice, even under reflection in axis 3, with $\sum_x w(x)=0$. The constant commutator cancels exactly. As $g\downarrow0$, $B_w/g$ and $E_w/g$ converge to linear Gaussian curls. Spatial reflection in axis 3 interchanges the two magnetic plaquettes and fixes the electric sum. The linearized transported plaquettes equal ordinary curls. Hence the magnetic row is odd, the electric row even, and all magnetic–electric covariances at any pair of times vanish. The Gaussian Hessian at the vacuum has the independent axis reflections for either action. Wick contraction therefore gives exactly three times the product of the one-color magnetic and electric reflected covariances for $g^{-4}\langle(\Theta F)F\rangle_g$ in this limit. [Hessian](../../gauge_block.md#3-gauge-invariant-action) · [Equality at the vacuum](../../plaquette_rotations.md#2-an-exactly-invariant-four-corner-action)

To fix a finite weight, first calculate in the infinite lattice Gaussian. At spatial momentum $(0,p,0)$ with $0<p<\pi$, the link polarizations in directions 1 and 3 are transverse eigenvectors by their independent axis reflections. Denote their eigenvalues at temporal momentum $k$ by $H_1(k,p)$ and $H_3(k,p)$. The magnetic row is $(e^{ip}-1)Y_3$ and the electric row is $-x(k)Y_1$. Their one-color time covariances at separation $d$ are, respectively,

$$
|e^{ip}-1|^2\int_{-\pi}^{\pi}\frac{\cos(dk)}{H_3(k,p)}\,\frac{\mathrm dk}{2\pi},
\qquad
\int_{-\pi}^{\pi}\frac{x(k)^2\cos(dk)}{H_1(k,p)}\,\frac{\mathrm dk}{2\pi}.
$$

On the transverse space the Hessian is bounded below by a positive constant times the scalar nearest-neighbor Laplacian symbol. Near zero this follows from its Maxwell leading term and the convergence of the lattice gauge line to the continuum longitudinal line with angular error bounded by a constant times the momentum norm. Away from zero it follows by positivity and compactness. On these two transverse axes $H_i(k,p)/(k^2+p^2)\to1$ as $(k,p)\to0$, since $J(0)=1$ in the source Maxwell Hessian. The second integral tends by domination to $c_\infty(d)$, the integral defining the infinite-lattice counterpart of $c_N(d)$. The first integral, divided by $p$, tends to

$$
\int_{\mathbb R}\frac{\mathrm ds}{2\pi(1+s^2)}=\frac12 .
$$

Indeed put $k=ps$, extend the integrand by zero outside $|ps|\le\pi$, and use $2-2\cos u\ge4u^2/\pi^2$ on this interval for domination. The two temporal signs in §2 now imply that the magnetic response is positive and the electric response negative for one common sufficiently small fixed $p>0$ and both $d=3,4$.

For a concrete sequence of finite weights take $\cos(px_2)$ on the spatial cube $[-M,M]^3$, zero outside it, apply the centered second difference in direction 2 and divide by the resulting $\ell^2$ norm. This gives real $w$, zero spatial sum and even parity in direction 3. With normalized Haar measure on spatial Fourier momentum, $|\widehat w|^2$ converges weakly as $M\to\infty$ to two equal point masses at $(0,\pm p,0)$. The squared Fourier transform of each normalized cube character is a product of Fejér kernels. The cross product tends to zero in $L^1$ by Cauchy–Schwarz on disjoint neighborhoods of the two centers and their complement. The second difference multiplies by $-x(q_2)$, nonzero at both centers. The temporal covariances of the two general spatial Fourier rows are bounded over the spatial momentum torus and continuous at both centers: the linear plaquette rows annihilate the gradient and have norm bounded by a constant times the four-momentum norm near zero. Their covariance against the transverse inverse is therefore bounded. For $q\ne0$ continuity also follows directly from the spectral gap on that temporal line. The finite-weight responses converge to the signed values above.

Fix a finite $M$ at which the four strict signs hold. Choose paths within a fixed box containing the support and its plaquettes. For $N$ sufficiently large the box embeds without wrapping. With this fixed weight the finite-volume Gaussian reflected covariances are ordinary four-dimensional Riemann sums of bounded functions, continuous except possibly at the common zero momentum. Dropping that zero mode has vanishing effect on the sums. Thus both Wick products are strictly negative for all sufficiently large compatible $N$. At each such $N$, §1 transfers the signs to the actual compact integrals for all sufficiently small positive $g$. The resulting polynomial uses neither winding lines nor coupling-dependent coefficients.

## 4. Consequence for continuum reconstruction

At fixed physical period $\ell$ the stencil has time separation $3\ell/N$ or $4\ell/N$. The argument gives no lower bound on $g_N$ along the running coupling $g^2=K/\log N$ for fixed $K>0$. Positivity of the renormalized correlation functions at fixed positive physical separation, and reconstruction of an interacting local net from them, remain open. [Milestone B02](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/milestones/catalog.md#b02)

Taking weak coupling before refinement gives a separate result at **fixed physical time separation**. A spatially averaged, dimensionless magnetic–electric test has reflected expectation exactly $-1/2$ in the finite-torus limit. Clipping and smooth spatial localization preserve its strict sign on a contractible box. The temporal spin structure is periodic. [Exact expectation](magnetic_sum.md) · [Compact insertions and local support](magnetic_zero_mode.md)

At the same finite period the smooth curvatures with zero spatial mean have positive Maxwell cylinder forms. The spatial winding probes have an exponential bound on the separated covariance error. Subsequent decompactification with the supports held fixed gives the three-color free Maxwell curvature hierarchy for arbitrary test means and its color-invariant vacuum observables. [Local curvature cylinders](local_photon_continuum.md) · [Winding probes](free_separation.md) · [Infinite-volume vacuum](infinite_volume.md)
