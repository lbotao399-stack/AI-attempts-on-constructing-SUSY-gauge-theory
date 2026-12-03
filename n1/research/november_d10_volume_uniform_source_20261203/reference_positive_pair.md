# The full connected scalar pair at positive physical mass and high stiffness

Choose $m_a=\mu a$ for a fixed $\mu>0$ in physical units and $\beta=a^{-18}$. Take $a$ sufficiently small that $m_a\le1/2592$. Use the original homogeneous Wilson–Majorana ensemble, all compact links, the spatially periodic and temporally antiperiodic spin structure, and the original denominator. Let $K$ be a fixed compact box and let $F\in C_c^\infty(K\times K)$ be any joint test. There is a single diagonal subtraction computed on the infinite **free** Wilson lattice, fixed independently of the periods. After that subtraction, the complete connected scalar two-insertion coefficient is uniformly bounded on this class of tests. It approaches the continuum free massive, correspondingly subtracted scalar pair in the following precise sense:

$$
 \lim_{P\to\infty}\ \limsup_{a\downarrow0}\
 \sup_{\min_\nu(aN_\nu)\ge P}
 \left|\mathcal H^{\rm ren}_{a,N}(F)-\mathcal H^{\rm ren}_{{\rm free},\mu}(F)\right|=0.   \tag{1}
$$

This controls every possible fixed-volume cutoff accumulation value as the volume grows. Existence of the inner limit at each fixed torus is a separate question. Equation (1) concerns the whole connected pair, including the cyclic temporal covariance and coincident sites, at this positive bare-mass and high-stiffness family.

### Actual kernel and its two-point comparison

For site-dependent additive mass $m_a+z_y$, differentiating the original signed partition twice gives, with $G=D_W^{-1}$, $t_u=\frac12\operatorname{Re}\operatorname{tr}_{12}G(u,u)$,

$$
 C_{N}(u,v)=\partial_{z_u}\partial_{z_v}\log Z\big|_0
   =\operatorname{Cov}_{U}(t_u,t_v)
    -\tfrac12\mathbb E_U\operatorname{Re}\operatorname{tr}_{12}[G(u,v)G(v,u)] .       \tag{2}
$$

Indeed $\partial\log\operatorname{Pf}(CD)=\frac12\operatorname{Tr}(D^{-1}\partial D)$ at this positive mass and $\partial G=-G(\partial D)G$. The derivatives are real by the original Majorana reality symmetry. The translation-invariant gauge probability in (2) is exactly the original positive-mass Pfaffian times the Wilson gauge weight divided by $Z$. The second derivative applies also for $u=v$, with no omitted contact. With each mass variation $a f$, the physical distribution on a joint test is $\mathcal H_{a,N}(F)=a^2\sum_{u,v} F(au,av) C_N(u,v)$. Define the flat lattice kernel $C_0(u-v)=-\frac12\operatorname{Re}\operatorname{tr}_{12}[G_0(u-v)G_0(v-u)]$, using the full infinite free Wilson inverse at the **same** mass $m_a$.

Choose $k=\lfloor P/(16a)\rfloor$ and take $P$ large enough relative to $K$ that all its sampled points lie in the concentric box of radius $k/2$, after a chart translation. In particular choose $P>2\operatorname{diam}_\infty K$ and all four seams outside the source chart, so $|u_i-v_i|\le N_i/2$ for every pair of sampled support points. For $a$ small the larger gauge chart is injective in every torus in (1). Use its single transported frame. Equations (3)–(7) of [the local resolvent proof](reference_locality.md) give simultaneously for all $u,v$ in this interior

$$
 \|G^{\rm frame}(u,v)-G_0(u-v)\|\le \varepsilon_U,\qquad
 \varepsilon_U=C\,[k^{-3}+\delta+m_a^{-1}(k^{-4}+\delta^2)] .                       \tag{3}
$$

In the two-residual identity use the free forward column based at $v$ and the free adjoint column based at $u$, allowing independent spin-colour basis vectors at the two points. Both are at distance at least $k/2-O(1)$ from the cutoff commutator annulus, so the direct pairing costs $Ck^{-3}$ and each residual norm $C(k^{-2}+\delta)$. The gauge frame at either endpoint cancels in the trace products in (2). Equation (3) is pointwise; the change of stiffness in this note is used to estimate its **second moment**. Every adjoint link distance is at most 2, so $\delta^4\le4\delta^2$. With the earlier $\mathbb E\delta^2\le Ck^8(1+\log\beta)/\beta$, this gives

$$
 \limsup_{a\downarrow0}\ \sup_{\min(aN_\nu)\ge P} a^{-3}\|\varepsilon_U\|_{L^2}
 \le C B(P),\qquad B(P)=P^{-3}+\mu^{-1}P^{-4}.                                   \tag{4}
$$

In fact the $L^2$ gauge contributions divided by $a^3$ are bounded by $C P^4(a^2+\mu^{-1}a)\sqrt{1+|\log a|}$ at fixed $P$. Positivity is used for the probabilistic Cauchy–Schwarz inequality. All topology and thermal holonomy remain integrated.

The two covariant diagonal readings $t_u,t_v$ differ from the same flat constant in $L^2$ by at most $C\|\varepsilon_U\|_2$. Hence the covariance in (2) has absolute value at most $C\|\varepsilon_U\|_2^2$. For the other term use the two mixed-entry estimates (3) before multiplying and the mass-uniform free Green bound $\|G_0(w)\|\le C(1+|w|_\infty)^{-3}$. This proves the pointwise estimate

$$
 |C_N(u,v)-C_0(u-v)|
 \le C\big[\|\varepsilon_U\|_2(1+|u-v|_\infty)^{-3}
               +\|\varepsilon_U\|_2^2\big].                                          \tag{5}
$$

The remaining singularity has integrable degree three in four physical dimensions. There are $O_K(a^{-4})$ possible first sites, and $\sum_{|w|_\infty\le C_K/a}(1+|w|_\infty)^{-3}\le C_K/a$ by counting shells. Summing (5) with the physical $a^2$ gives

$$
 \limsup_{a\downarrow0}\sup_{\min(aN_\nu)\ge P}
 |\mathcal H_{a,N}(F)-\mathcal H_{a,\rm flat}(F)|
 \le C_K\|F\|_\infty\,[B(P)+B(P)^2].                                                 \tag{6}
$$

The infinite lattice sum for $\mathcal H_{a,\rm flat}(F)$ agrees with the same chart quadrature. This bound includes all sites of the diagonal; it costs no derivatives of $F$ for the original-minus-flat comparison.

### Common local subtraction and the free limit

Replace $F$ by $(F(X,Y)+F(Y,X))/2$ in the formulae of this section, including the diagonal jet. The two bare Hessians are symmetric, so their values and estimates are preserved and this prescription gives a symmetric renormalized Hessian. Choose once and for all a real $\theta\in C_c^\infty(\mathbb R^4)$ equal to one near zero. The compactly cut-off diagonal jet of total order two is

$$
 JF(X,Y)=\theta(Y-X)\sum_{|\alpha|\le2}
         \frac{(Y-X)^\alpha}{\alpha!}\,(\partial_2^\alpha F)(X,X).
$$

Use the **same** counterterm $\mathcal H_{a,\rm flat}(JF)$ at all physical periods. Its dependence on $F$ is only through values and derivatives on the full spacetime diagonal. Its numerical coefficients are finite lattice moments of the free kernel against the prescribed displacement cutoff; they require neither the torus size nor the interacting state. Set $\mathcal H^{\rm ren}_{a,N}(F)=\mathcal H_{a,N}(F)-\mathcal H_{a,\rm flat}(JF)$. By (6) it suffices to estimate the flat reading on $F-JF$.

On a neighbourhood of the diagonal $|F-JF|\le C\,\max_{|\alpha|=3}\|\partial_2^\alpha F\|_\infty\,|X-Y|^3$. Its full support lies in a fixed enlargement of $K\times K$. The contribution to the flat reading from $|X-Y|_\infty\le\eta$ is bounded by $C_K\|F\|_{C^3}(\eta+a)$ for sufficiently small $\eta$: the $w=0$ term is zero and the remaining shell sum uses $(1+|w|_\infty)^{-6}(a|w|_\infty)^3$. Away from the diagonal it is bounded by the same finite-order compact-test seminorm with a constant depending on $\theta,K$. This proves a genuine volume-uniform bound on the renormalized connected source for arbitrary compact joint tests.

For completeness, when $aw_a\to W\ne0$, $a^{-3}G_0(w_a)$ converges locally uniformly off zero to the continuum Euclidean kernel $S_\mu(W)$ whose Fourier symbol is $(\mu+i\gamma\cdot p)^{-1}$ in the Wilson convention of the local resolvent proof. To see this, put $p=a\xi$ in the free inverse Fourier integral. For $\xi$ in a fixed compact momentum box the matrix $aD_{\mu a}(a\xi)^{-1}$ converges to the displayed inverse and is bounded by $1/\mu$. Use a smooth momentum cutoff at $|\xi|\le R$. For $aR\le\rho\le1$, each remaining smooth momentum annulus of lattice radius $\rho$ contributes at most $C_W(\rho/a)^{-2}$ to the rescaled kernel by the fifth-order integration-by-parts estimate for (5) of the local proof. The sum is $O_W(R^{-2})$; the smooth region outside the small lattice-momentum ball contributes $O_W(a^2)$. The same integrations by parts give convergence of the smooth-cutoff continuum Fourier integral off zero. These bounds are uniform for $W$ in compact sets away from zero. Thus ordinary Riemann convergence away from the diagonal, followed by the preceding $\eta$-estimate as $\eta\downarrow0$, gives

$$
 \mathcal H^{\rm ren}_{{\rm free},\mu}(F)=
 -\tfrac12\int_{\mathbb R^4\times\mathbb R^4}
   (F-JF)(X,Y)\,\operatorname{Re}\operatorname{tr}_{12}
       [S_\mu(X-Y)S_\mu(Y-X)]\,dX\,dY .
$$

Together with (6) this proves (1). The subtraction fixes one scheme; it makes no identification with a supersymmetric Ward prescription. For the mixed **logarithmic** mass profile $m(z)=x\exp[(a/x)(s f+t g)]-1$, $x=1+m_a$, the new local term is $(a^2/x)\sigma_{a,P}\sum_u (fg)(au)$. Its joint version evaluates $F$ on the diagonal. Subtract its infinite-flat counterpart as well. By (1) of the local resolvent proof this additional difference vanishes at every fixed physical period at the $a^{-2}$ scale. The same two-point result follows. Interacting critical masses, the negative bare interval, higher connected composites and the entire hierarchy remain outside this theorem.
