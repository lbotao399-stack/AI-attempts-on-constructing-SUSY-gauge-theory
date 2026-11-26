# Isotropic and six-orientation gauge tuning with one thermal Majorana field

Use the funded October $SU(2)$ lattice at fixed physical period. Let $N$ be the side in sites, $V=N^4$, and $\beta$ the bare inverse coupling in the normalized price $1-q_P$ with $q_P=\operatorname{tr}_{\bf2}(U_P)/2$. Keep the original signed Majorana normalization with bare mass $m$. Give each geometric plaquette orientation $P$ one positive multiplier $\lambda_P$. The action coefficient of a plaquette in this orientation is $\beta\lambda_P$. Let $E_P$ sum its $V$ defects over spacetime.

For targets in any compact subset of $(0,\infty)^6$ and any mass window $|m|\le\delta_N\to0$, at all sufficiently large cutoffs there are positive coefficients satisfying **all six exact equations**

$$
\frac{\beta}{V}\langle E_P\rangle_{m,\lambda}=y_P .
$$

There is one real-analytic limiting map from these targets to the six positive multipliers. A choice of finite solutions converges to it uniformly on every such compact target set and mass window. For the original isotropic gauge dial, prescribing the averaged scaled defect $y>0$ likewise gives an actual common multiplier $\lambda_N(y,m)$ with

$$
\frac{\beta}{6V}\sum_{\substack{P\\\mathrm{six\ plane\ orientations}}}
   \langle E_P\rangle_{m,\lambda_N}=y,
\qquad
\lambda_N(y,m)\longrightarrow\frac{3}{4y}.
$$

The scaling $\beta$ on the left is the original funded reference coefficient, held fixed while the stiffness is tuned. The mass can have either sign in the given window. [October finite law, running and normalization](selected_lattice_curvature.md)

**Signed pressure.** For the oriented partition $Z_m$ put $p_N(\lambda)=V^{-1}\log[Z_m(\lambda)/Z_m(1)]$. The physical transfer gives a strictly positive denominator at positive stiffnesses and $m>-1$. Direct Haar differentiation with the original Pfaffian gives $-\partial_{\lambda_P}p_N=\beta\langle E_P\rangle_{m,\lambda}/V$, also for a temporal plane. On each compact rectangle inside the positive octant the pressures converge uniformly in the multipliers and the mass window to

$$
p(\lambda)=-\frac32\int_{[-\pi,\pi]^4}
 \log\det_{\operatorname{ran}\Pi(k)}(\Pi(k)\Lambda\Pi(k))\,\frac{d^4k}{(2\pi)^4},
$$

where $\Lambda$ is diagonal with the six entries $\lambda_P$ and $\Pi(k)$ projects onto the range of the lattice curl in one Maxwell color. The box determinant and rank comparison in the [spatial calculation](funded_spatial_tuning.md) work for all six entries. The spectra stay uniformly away from zero on the rectangle. The Fourier Riemann sums converge uniformly there, for example by their common Lipschitz bound in the multipliers and a finite net. The signed fermion pressure has the same additive limit for every sequence of these positive multipliers and masses $m_N\to0$, giving uniform cancellation after subtracting the unit-multiplier pressure. [Signed mass-pressure proof](../wilson/signed_window/physical_pfaffian_mass_pressure.md) · [Six-orientation pure determinant](../wilson/signed_window/pure_su2_pressure_ratio.md)

**The isotropic solution.** When all six entries equal $\lambda$, the nonzero-momentum curl has rank three, hence $p(\lambda)=-(9/2)\log\lambda$. The function $p(\lambda)+6y\lambda$ has its unique minimum at $3/(4y)$. On any closed positive interval containing this minimum in its interior, uniform convergence of $p_N$ forces all minimizing choices of $p_N(\lambda)+6y\lambda$ on the interval to approach it. They are interior at large cutoff and therefore solve the exact averaged equation above. A single interval works for a compact positive target set. This argument uses pressure values and the differentiability of the signed finite partition.

**The six-dimensional Hessian.** Write $s_i=|e^{ik_i}-1|^2$, with $i$ a lattice axis, and $S$ for their sum. Put $b=\int s_i s_j/S^2$ for distinct axes, with normalized momentum measure as above. Permutation symmetry gives $0\le b\le1/16$. At the unit multipliers, the Hessian has diagonal $(3/2)(1/2-4b)$, off-diagonal $3b/2$ when the two orientations share an axis, and zero between disjoint orientations. This follows by differentiating the log determinant twice. The adjacency matrix connecting pairs of planes sharing an axis has least eigenvalue at least $-2$. Indeed adding $2I$ gives the Gram matrix of the incidence vectors of the six edges on four axes. Hence the Hessian is at least $(3/2)(1/2-6b)I\ge(3/16)I$. On a rectangle with largest multiplier $M$ the log determinant Hessian bound in the [spatial calculation](funded_spatial_tuning.md) gives
$$
D^2p(\lambda)[u,u]\ge\frac{3}{16M^2}|u|^2 .
$$

**The image of the limiting gauge response.** Consider any plane $P=(i,j)$, and let $r,t$ denote the two complementary axes. At each nonzero momentum let $A=\Pi\Lambda\Pi$ restricted to its range and $u=\Pi e_P$ for the unit coordinate vector of the plane. Its squared norm is $w=(s_i+s_j)/S$. Since $A$ contains the positive summand $\lambda_P uu^*$, $\lambda_P\langle u,A^{-1}u\rangle\le1$. When $w>0$, Cauchy–Schwarz and $\lambda_Q\le M$ give
$$
\langle u,A^{-1}u\rangle
\ge\frac{w^2}{\langle u,Au\rangle}
\ge\frac{w^2}{\lambda_P w^2+M(w-w^2)}
=\frac{1}{\lambda_P+M(s_r+s_t)/(s_i+s_j)} .
$$

Integrate over $|k_i|,|k_j|\ge\pi/2$ and $k_r^2+k_t^2\le1$, writing $k_\alpha$ for the momentum component on axis $\alpha$. On this region $s_i+s_j\ge4$, $s_r+s_t\le k_r^2+k_t^2$. The first pair of momentum components has normalized measure $1/4$, and radial integration of the other two components gives
$$
\frac{3}{8\pi M}\log\!\left(1+\frac{M}{4\lambda_P}\right)
\le -\partial_{\lambda_P}p(\lambda)
=\frac32\int\langle u,A^{-1}u\rangle\,\frac{d^4k}{(2\pi)^4}
\le\frac{3}{2\lambda_P}.
$$

For a compact positive target set choose $M$ greater than $1$ and $3/(2\min_{y,P}y_P)$. Choose $0<\epsilon<M$ small enough that the logarithmic lower bound at $\lambda_P=\epsilon$ exceeds $\max_{y,P}y_P$. The function $p(\lambda)+y\cdot\lambda$ has a strictly inward descent direction at every face of $[\epsilon,M]^6$. Its minimum on the rectangle lies in the interior. The positive Hessian gives uniqueness throughout the positive octant, and the analytic implicit function theorem gives a global real-analytic inverse on the positive target octant. The same argument with all temporal multipliers fixed at one extends the limiting three-spatial-stiffness inverse to the whole positive spatial target octant. The finite spatial inverse is unique by transfer positivity. The lower-face estimate is due to the independent Wilson-route review. [Spatial proof and review](funded_spatial_tuning_review.md)

**Return to the signed lattice.** Let $\lambda(y)$ denote the limiting minimizer and let $\lambda_N$ be any minimizer of $p_N(\lambda)+y\cdot\lambda$ on the chosen rectangle. With $\eta_N$ the uniform error in the pressure on the rectangle and mass window, strong convexity gives
$$
\frac{3}{32M^2}|\lambda_N-\lambda(y)|^2\le 2\eta_N .
$$
The limiting minimizers for the compact target set have positive distance from the boundary, by continuity of the inverse. All finite minimizers on that rectangle are therefore interior at sufficiently large cutoff, giving the six exact signed equations. The proof establishes existence and uniform convergence of minimizing choices. For $m>0$ the Pfaffian is strictly positive on every background. Then the full six-plane Hessian is the covariance matrix of the extensive defects times $\beta^2/V$. A nonzero linear combination takes different values on the identity configuration and on one with constant noncommuting links in exactly one plane whose coefficient is nonzero. Full support makes its variance strictly positive. At $m=0$ the Pfaffian is nonnegative by continuity from positive mass. It is real analytic on the connected product of link groups and has positive integral by the thermal transfer. Its nonzero set is therefore dense, so the same full-support variance argument gives uniqueness also at zero mass. At general signed masses finite uniqueness and continuity of the six-coefficient choices remain open.

**The six signed means at arbitrary fixed positive multipliers.** On every compact subset of the positive octant, all six components of $-\nabla p_N$ converge uniformly to $-\nabla p$, also uniformly over the vanishing mass window. A spatial component uses the convex secants in the [spatial calculation](funded_spatial_tuning.md). For a temporal plane hold all other multipliers fixed, and write $x=\beta\lambda_P$ for its stiffness. Denote the positive one-link electric eigenvalue in representation dimension $d$ by $\lambda_d(x)=2e^{-x}I_d(x)/x$, where $I_d$ is the modified Bessel function.

Double only this plane from $x$ to $2x$. The uniform pressure comparison on the enlarged compact box bounds the log partition ratio divided by $V$. Interpolate the logarithms of the marked one-link eigenvalues in the positive electric transfer. All the other electric factors commute with these spectral multipliers, and the spatial factor is the same at both ends. The convex first secant bounds the thermal expectation of $\log[\lambda_d(2x)/\lambda_d(x)]$, averaged over the marked bonds. There are $V_s$ such bonds per slice and $N V_s=V$ over a period. For unbounded spectral logarithms truncate them from above before interpolating, then pass to the limit by monotone convergence, as in the original transfer estimate. The one-link lower bound is $x(\sqrt{1+[d/(2x)]^2}-1)-(5/2)\log2$. Rationalizing the square root bounds this below by a positive constant times $\min(d,d^2/x)$ minus $(5/2)\log2$. Thus the averaged electric expectation of $\min(d,d^2/x)$ is uniformly bounded on the box. [Electric interpolation and Bessel ratios](../wilson/signed_window/physical_running_pressure.md)

For $x\ge1$ the source's Bessel estimate is $x^2(\log\lambda_d)''(x)\ge-C[1+\min(d,d^2/x)]$. At the current stiffness compare the actual kernel to the exponential interpolation tangent to each of its spectral logarithms. The log partition of the latter is convex. The two first derivatives agree. Their second derivative difference per site is the thermal expectation of the one-link spectral log curvature, averaged over the same marked bonds. Locally uniform factorial decay of the eigenvalues justifies differentiation at fixed cutoff. Multiplying by $\beta^2$ and using $\beta^2/x^2=1/\lambda_P^2$ gives $\partial^2_{\lambda_P}p_N\ge-C'$ on the box, uniformly in the mass window. [One-link curvature and tangent interpolation](../wilson/signed_window/physical_plaquette_coefficient.md)

Apply the two coordinate secants to $p_N+C'\lambda_P^2/2$ in this coordinate. Uniform pressure convergence and smoothness of the limiting pressure give convergence of the partial derivative on every smaller box. This works separately for all three temporal orientations. In particular every exact finite solution lying in a fixed compact positive rectangle has the same limiting gauge multipliers for converging targets, by injectivity of the limiting gradient. The estimates give no lower bound on the finite signed Hessian in arbitrary joint directions.

**Exact matching to the finite October Wilson law.** Use $\kappa$ for the six bare stiffness multipliers in the pure Wilson integral on the very same lattice. Denote pure expectations by $\langle\cdot\rangle_{\mathrm g,\kappa}$. Take the six targets from this integral before passing to a limit:

$$
y_{N,P}=\frac{\beta}{V}\langle E_P\rangle_{\mathrm g,\kappa}.
$$

The pure pressure has the same determinant limit $p$. Its finite Hessian is a positive covariance matrix. Applying upper and lower coordinate secants to the pure pressure on a slightly larger positive rectangle gives $y_N\to-\nabla p(\kappa)$ uniformly for $\kappa$ in every fixed compact subset of the positive octant. These targets therefore lie in a compact subset of the positive target octant for all sufficiently large $N$. The preceding inverse gives, for every prescribed $|m|\le\delta_N\to0$, solutions with

$$
\langle E_P\rangle_{m,\lambda_N}=\langle E_P\rangle_{\mathrm g,\kappa}
\quad\text{for every orientation }P,\qquad
\max_{P}\left|\frac{\lambda_{N,P}}{\kappa_P}-1\right|\longrightarrow0
$$

uniformly over those masses and pure multipliers. Indeed, the limiting inverse sends $-\nabla p(\kappa)$ to $\kappa$. Translation invariance gives the same equality at each elementary plaquette of the specified orientation. Translating the thermal seam back to its original location changes the sign of all twelve real Grassmann variables at each shifted site, with Jacobian $(-1)^{12}=1$.

For the published isotropic Wilson law take every $\kappa_P=1$. At unit stiffness the six limiting means are equal by axis symmetry, and their sum is $9/2$ by the diagonal pressure formula. Thus each target tends to $3/4$. With the **single** isotropic dial the finite averaged defects agree exactly and $\lambda_N\to1$. With six dials each finite orientation agrees separately and all six ratios tend to one. The result controls relative stiffness. An absolute bound tending to zero for $\beta(\lambda_{N,P}-\kappa_P)$ would require a rate. [Pure plaquette on the funded sequence](selected_lattice_curvature.md)

**A continuous path of exact matches through the mass interval.** At one sufficiently fine cutoff fix the pure targets $y_N$ above, and take a closed interval $[l,u]\subset[-\delta_N,\delta_N]$ with $l<u$. Work in the positive rectangle $[\epsilon,M]^6$ selected for the compact target set. The six-component finite residual is $\nabla_\lambda p_N(\lambda,m)+y_N$. Its component on each lower face is strictly negative, and on each upper face strictly positive, uniformly in $m$, by the limiting face estimates and the six-gradient convergence. The straight interpolation to $\nabla p(\lambda)+y_N$ preserves these signs. The Brouwer degree on the rectangle interior is therefore $+1$: the limiting residual has one interior zero with positive definite derivative.

Let $G$ be any continuous real mass residual on the closed rectangle times $[l,u]$. Suppose $G<0$ at all gauge zeros on $m=l$, and $G>0$ at all gauge zeros on $m=u$. Deform its value linearly to $2(m-l)/(u-l)-1$ with the gauge residual fixed. On either mass face a gauge zero keeps a strict mass sign throughout this deformation. On a lateral face a gauge component already has strict sign. With the affine mass component now fixed, deform the gauge residual to its limiting value as above. The final seven-dimensional map has one zero and positive determinant there. The original joint degree is $+1$, so a simultaneous zero exists. Reversing both mass signs gives degree $-1$.

The set of exact gauge matches in this closed box is compact semianalytic. Indeed at fixed cutoff the Pfaffian is polynomial in $m$, the compact Haar integral is real analytic in all six stiffnesses, and the thermal partition is positive on a neighborhood of the box. By the triangulation theorem for compact semianalytic sets it has finitely many connected components, each path connected. If no component met both mass faces, let one compact union consist of all components meeting $m=l$ and the other of the remaining components. Both are nonempty by the fixed-mass degree. Distance to the first union minus distance to the second is strictly negative on the first and strictly positive on the second. Using this continuous function as $G$ contradicts the joint-degree conclusion. Hence a continuous path of **exact finite Wilson plaquette matches** joins the mass faces. The path may turn in the mass coordinate. Its stiffnesses converge uniformly to $\kappa$ along the entire path by the six-gradient convergence and injectivity on the fixed rectangle. The same argument in one gauge dimension gives a path matching just the averaged defect with a common isotropic stiffness. [Semianalytic triangulation, Łojasiewicz](https://numdam.org/item/ASNSP_1964_3_18_4_449_0/)

For the physical Ward equation the remaining finite input is the sign of its actual residual at the ends of a matching path. If the residual uses a quotient, its denominator must stay nonzero there and along the chosen path. The all-scale problem also requires admission of the generated gauge and fermion activities at the next October step. [Independent review](funded_isotropic_tuning_review.md) · [Coupled route](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/120)
