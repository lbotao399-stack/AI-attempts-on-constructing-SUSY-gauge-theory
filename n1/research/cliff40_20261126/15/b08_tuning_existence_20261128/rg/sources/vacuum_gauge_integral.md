# Integrating the fine gauge fluctuations at the coarse vacuum

Fix the physical three-to-one edge projection $\pi$ of the [spacing comparison](gauge_spacing.md). Let $V_c$ count coarse sites, so the fine lattice has $81V_c$ sites. At $\pi U=\mathbf1$ integrate over the conditional Haar measure of that comparison restricted to fine admissible links. Write the gauge exponent as $S_g[U]/g^2$, with $S_g$ the unit-coupling [matched gauge action](gauge_block.md) and $g>0$ the bare coupling. Denote by $\mathcal W(\not D[U])$ the [subtracted, positively oriented adjoint gluino weight](fermion_refinement.md).

**Proposition.** The fundamental admissibility threshold can be chosen independently of the periods so that in the tree gauge below $S_g$ dominates a positive constant times the squared norm of all free fine link logarithms on the whole fiber. For every fixed finite lattice,

$$
\lim_{g\downarrow0}
\frac{\displaystyle\int_{\pi^{-1}(\mathbf1)}
 e^{-S_g[U]/g^2}\mathcal W(\not D[U])\,\mathrm dH}
{\displaystyle g^6\,\mathcal W_{\rm reg}(\mathbf1)
 \int_{\pi^{-1}(\mathbf1)}e^{-S_g[U]/g^2}\,\mathrm dH}
=96\left(\frac{\sigma^2}{V_c}\right)^3 .
$$

Here $\mathcal W_{\rm reg}(\mathbf1)$ is the positive vacuum factor with the twelve constant gluino modes set aside, specified in §3. The positive number $\sigma^2$ is the 26-momentum sum in §4, independent of $V_c$. The limit is for the full conditional integration over fine gauge fields at the coarse identity. The convergence rate in $g$ has not been bounded uniformly in $V_c$.

## 1. Tree gauge at fixed coarse links

Partition the fine sites into cubes $3x+\{0,1,2\}^4$ rooted at the coarse sites $3x$. From the root to each fine vertex use the path that takes the coordinate directions in increasing order. These paths form a tree of depth at most eight. A unique gauge transformation equal to one at the roots sets the tree links to the identity. Each coarse edge starts with two tree links, so its last link is also fixed to the identity on the vacuum fiber.

Haar invariance gives independent Haar measure on every remaining link. Indeed the tree link variables can be replaced successively by their partial products from the root, using translation invariance of Haar measure at each step. These gauge rotations enter the other links only by left and right translations, preserve each coarse edge product, and integrate to one. Equivalently, omit the last link of each coarse edge using the conditional Haar formula before fixing the forest. All forest links are independent of these omissions. There are $3(81V_c-V_c)$ free **group** variables, hence $9(81V_c-V_c)$ real coordinates.

For any remaining edge, go from its root to its initial endpoint, cross the edge, and reverse the tree path to the final root. If the roots differ, return along the inverse coarse edge. On the periodic cover this is a closed word of at most $8+1+8+3=20$ unit steps. Its holonomy in tree gauge is precisely the original edge variable. Sorting the word by axis takes at most $190$ adjacent exchanges. Each exchange inserts one conjugate of an elementary plaquette or its inverse. The sorted word cancels. With the admissibility bound of the spacing comparison,

$$
\|1-U_e\|\le190\,\varepsilon/2 .
$$

At the linearized level the same identity writes the Lie algebra variable $u_e$ as a signed sum of at most $190$ fine curls $(\mathrm du)_p$ of the link one-form $u$. Here the tree and the coarse-path components are zero. All plaquettes used lie at bounded distance from $e$, and only a bounded number of translated words can use any given plaquette, including with multiplicity after periodization. With the indicated increasing-axis tree, insertion sorting gives absolute row sums at most $18$ after collecting equal covering plaquettes. Summing their absolute coefficients over all translated rows meeting a plaquette gives at most $36$. These integers are certified by enumerating the $240$ representative free edges, checking their signed boundaries on the cover, and grouping the absolute column coefficients by plaquette and site modulo three. Periodization can only decrease the bounds. The row and column inequality now gives

$$
\|u\|_2^2\le 18\cdot36\,\|\mathrm du\|_2^2=648\,\|\mathrm du\|_2^2 .
$$

These norms use counting on the fine edges and plaquettes and the Pauli color metric of the action. The inequality controls all spatial momenta on the constrained tangent space. [Exhaustive integer certificate](vacuum_gauge_integral.py)

## 2. Uniform coercivity of the interacting gauge action on this fiber

Let $H_g(k)$ and $H_W(k)$ be the matched and Wilson plaquette Hessians at the vacuum from the [gauge-action derivation](gauge_block.md). On the complement of the gauge line at real momentum $k\ne0$, $H_g(k)\ge c H_W(k)$ with a single $c>0$. Away from $k=0$ this follows by compactness from $H_g(k)\ge L_s(k)^2 H_W(k)$ and the strictly positive scalar kernel $L_s$. Near zero the physical image is the Maxwell Hessian conjugated by $J(k)$ with $\|J(k)-\mathbf1\|\le C|k|$, and the Hessian error is bounded by $C|k|^4$. The lattice longitudinal unit direction differs from the continuum one by at most $C|k|$ up to phase. The resulting transverse Rayleigh quotient relative to $H_W(k)$ tends uniformly to one. Both quadratic forms vanish on gradients. Section 1 now gives $\langle u,H_g u\rangle\ge c_0\|u\|_2^2$ on the constrained tree slice, with $c_0>0$ independent of size.

For the nonlinear estimate write $F(u)=(F_{\nabla'},L_{s,U}P)$ for the two curvature expressions whose squared norm gives $2S_g$, at $U=\exp u$ link by link. On a fixed small sup-norm ball in these real link coordinates,

$$
\|D^2 F(u)[v,w]\|_{L^2\oplus\ell^2}
\le C\|v\|_\infty\|w\|_2
$$

uniformly in the periods. To verify the bound, identify the reconstructed projector with its flat image by the pointwise polar map. On this ball it and the connection have bounded link derivatives through order two in every fixed spatial derivative norm: Craig's spatial weights have fixed support, the link products have bounded length, and the matrix contour for the projector has a uniform gap. Each such local differentiated factor with one $w$ insertion is bounded by a finite sum of nearby $|w_e|$. This defines a bounded map $\ell^2\to L^2$ by bounded overlap. The second insertion is bounded pointwise by $C\|v\|_\infty$. [Craig, Appendix A](https://arxiv.org/html/2610.09093v1#A1)

In $K_{\nabla^0}$ the parallel transport along displacement $z$ is unitary. A differentiated transport is an integral of transported connection variations along the segment, each insertion bounded by $|z|$ times its local field bound. A spatial derivative at fixed displacement translates the segment and differentiates the connection coefficients. This introduces at most one additional insertion with polynomial growth in $|z|$. For a term containing $w$, take its $L^2$ norm by integrating the norms of translates along that segment. The other factors are bounded in supremum norm. The kernel $K(z)$ is integrable with an exponential weight. All resulting polynomial weights in $|z|$ therefore integrate uniformly. For the covariant lattice kernel $L_{s,U}$, differentiation inserts variations along the bounded number of coordinate-order paths of each displacement, with at most polynomial growth in path length. Its exponentially summable kernel gives the same estimate by discrete translations. Products in the curvature of $\nabla'$ have one $L^2$ factor and bounded other factors. These estimates apply on the periodic cover, with identical constants.

Since $F(0)=0$ and $\|DF(0)u\|^2=\langle u,H_g u\rangle$, Taylor's formula gives $\|F(u)-DF(0)u\|\le C\|u\|_\infty\|u\|_2$. Choose a fixed sup radius so the right side is at most $\sqrt{c_0}\|u\|_2/2$. Then decrease $\varepsilon$ once so that §1 places every principal tree-gauge link logarithm in that ball. The norm of the logarithm is bounded by a fixed multiple of $\|1-U_e\|$ there. The segment from zero to the logarithms stays inside the larger reconstruction chart used for differentiation. Consequently, on the entire admissible vacuum fiber,

$$
\boxed{S_g[\exp u]\ge \tfrac18 c_0\|u\|_2^2 .}
$$

There is a volume-independent bound on bosonic fluctuations **under the conditional gauge integral**. Write $d=9(81V_c-V_c)$ and $Z_{\rm bos}(g)$ for the denominator integral before the two prefactors in the proposition. In tree gauge each free link has a Haar coordinate Jacobian bounded above and below by positive constants in the specified ball. For $0<g\le g_0$ a product cube of coordinate half-width $g$ is fine-admissible if $g_0$ is chosen sufficiently small. The same derivative bounds give $S_g[\exp u]\le C\|u\|_2^2$ on that cube. Integrating just the cube gives a lower bound, and integrating the upper Gaussian from the boxed coercivity estimate on all of $\mathbb R^d$ gives the other bound. There are positive constants $b,B$, independent of volume, such that $(bg)^d\le Z_{\rm bos}(g)\le(Bg)^d$. For $g\le g_0/\sqrt2$, Jensen's inequality under this normalized **bosonic** measure gives

$$
\exp\!\left(\frac{\langle S_g\rangle_{\rm bos}}{2g^2}\right)
\le\frac{Z_{\rm bos}(\sqrt2 g)}{Z_{\rm bos}(g)}
\le(\sqrt2 B/b)^d,\qquad
\frac1d\langle\|u\|_2^2\rangle_{\rm bos}
\le\frac{16}{c_0}g^2\log(\sqrt2 B/b).
$$

This estimate extends to a gauge measure weighted by the actual gapped fine gluino factor $\mathcal W(L)$. Its logarithm has absolute value bounded by $C(81V_c)$, independently of the periods. Multiplication changes the log partition bounds above by at most that amount, and the ratio $81V_c/d=9/80$ is fixed. Jensen's argument therefore gives $\langle\|u\|_2^2\rangle/d\le C'g^2$ also with this factor included. For the *full* gluino given a scalar mass $0<m\le1$ in fine lattice units, the same argument gives

$$
\frac1d\langle\|u\|_2^2\rangle_{g,m;\,\pi U=\mathbf1}
\le C g^2(1+|\log m|).
$$

Indeed the massive squared Dirac heat trace equals $e^{-m^2t}H(t)$, with the mass-dependent local subtractions of the [fermion calculation](fermion_refinement.md). Its subtracted short-time integral has absolute value at most $C(81V_c)$ uniformly for $0\le m\le1$. Its long-time integral is bounded by $H(1)\int_1^\infty e^{-m^2t}\,\mathrm dt/t\le C(81V_c)(1+2|\log m|)$, since $H$ is decreasing. This gives the required upper and lower bounds on the massive weight at every point of the fiber, with the same mass and local subtractions in both partition functions used by Jensen's inequality. The estimate applies along $m\downarrow0$ if $g^2|\log m|\to0$. At $m=0$ the [radial Pfaffian argument](massless_partition_bound.md) gives a size-uniform bound for normalized fluctuations on this fiber. The next sections determine the first nonzero coefficient of the massless conditional integral at each finite size.

## 3. The first nonzero term of the conditional integral

Counting low Dirac eigenvalues on the integration cube improves the preceding positive-mass estimate to allow $m=N^{-2}$ on an $N^4$ torus of fixed physical size, and also controls the unconditional gauge action per site. [Vanishing physical mass](gluino_mass_bound.md)

On the fine lattice use the finite site Dirac operator $D$ in the exact factorization of $\mathcal W(\not D)$. At the vacuum split off its twelve constant spinors using the orthonormal constant Fourier basis. Its complementary block is invertible. In a neighborhood it can be eliminated by the finite antisymmetric Schur formula for the Majorana matrix $CD$. Define $\mathcal W_{\rm reg}(\mathbf1)$ to be $\mathcal W(L)$ at the vacuum times the oriented Pfaffian of this complementary block of $CD$, times the Pfaffian of $C$ on the constant spinors, divided by the full site $\operatorname{Pf}(2C)$. The positive-mass orientation gives a positive number. This keeps the contact and the proper-time normalization of the [exact factorization](fermion_refinement.md).

For a tangent field $u$ let $\bar u$ be its $4$-by-$3$ matrix of fine-site means by direction and adjoint color. The Schur derivative on constants is $d(\bar u)=\gamma^\mu\operatorname{ad}(\bar u_\mu)$ by translation covariance and the flat single-axis response. Derivatives of the covariance average do not contribute on this kernel: the original zero-mode lift is constant and its blocking residual is zero. Equivalently use the Schur derivative of the full augmented matrix on its null vectors. The [constant-spin Pfaffian](zero_mode_quantum.md) gives

$$
\lim_{g\downarrow0}\frac{\mathcal W(\not D[\exp(gu)])}
 {g^6\mathcal W_{\rm reg}(\mathbf1)}
=\frac{\operatorname{Pf}(C d(\bar u))}{\operatorname{Pf}C}
=4\det(\bar u^T\bar u).
$$

This holds also when the leading Pfaffian vanishes. At fixed finite size the weight is bounded by $C_{V_c}\|u\|_2^6$ near zero by the Schur formula, and on the rest of the admissible slice by boundedness of the finite Pfaffian and the heat factor. Enlarging $C_{V_c}$ gives the same sixth-power bound there. Rescale every independent Haar logarithm by $g$. Section 2 supplies an integrable bound proportional to $(1+\|u\|_2^6)e^{-c_0\|u\|_2^2/8}$ at this fixed dimension. The Haar Jacobian is bounded in the chart and tends to its value at zero. Every fixed tangent vector after rescaling is eventually admissible. Dominated convergence in the numerator and denominator identifies the required coefficient with the expectation of $4\det(\bar u^T\bar u)$ in the centered constrained Gaussian with Hessian $H_g$.

## 4. Computing the constrained Gaussian

Coarse translations preserve the forest, the constraints and the free quadratic action. The fine-site mean sees only their invariant subspace, the fields periodic on a single $3^4$ cell. Orthogonality of the other translation eigenspaces in the Gaussian leaves the restricted action on this one cell multiplied by $V_c$. The color components are independent copies.

For one color, separate the constant part $\bar u_\mu$ from a zero-mean periodic fine one-form $v_\mu$ on this cell. The linear constraint on the coarse edge in direction $\mu$ is $\bar u_\mu=-\tfrac13\sum_{\substack{j=0,1,2\\\text{fine edge segments}}}v_\mu(j\hat\mu)$. This line average kills every periodic gradient because the edge wraps the cell. The Maxwell quadratic form depends only on the transverse part of $v$. For each nonconstant momentum one may therefore integrate in transverse Fourier coordinates after eliminating the four means with these equations. More explicitly, gradient shifts leave both the constraints and the observables invariant, and the tree slice is a linear complement to the gradients with gauge parameter zero at the root. A change to any other complement has a constant Jacobian which cancels in the Gaussian expectation.

With fine Fourier plane waves normalized on $81$ sites, the line average has coefficient $1/\sqrt{81}$ if $k_\mu=0$ and zero otherwise. The inverse $H_g(k)^+$ below is the inverse on the orthogonal complement of the gauge line and zero on that line. The unit coordinate one-form $e^\mu$ in the specified direction is orthogonal to the gauge line when $k_\mu=0$. Independent coordinate reflections make the covariances between different directions zero, and axis permutations on the one cell give the same diagonal covariance in each direction. In the orthonormal Pauli color basis each entry of $\bar u$ is therefore an independent centered real Gaussian of variance $\sigma^2/V_c$, with

$$
\boxed{\displaystyle
\sigma^2=\frac1{81}
\sum_{\substack{k\in\{0,\,2\pi/3,\,-2\pi/3\}^4,\ k\ne0,\ k_\mu=0\\
                 \text{one-cell Fourier momenta}}}
\langle e^\mu,H_g(k)^+e^\mu\rangle>0 .}
$$

Here $\mu$ is any one fixed direction, with no contraction. Each of the 26 summands is positive. The matched kernel also gives an explicit upper bound. For $j$ nonzero transverse components of $k$, the Wilson eigenvalue is $3j$. Parseval on a unit cell for its unit-modulus plane wave gives the reciprocal-image sum $\sum_{\substack{l\in\mathbb Z^4\\\text{reciprocal images}}}\Pi(k+2\pi l)^2=1$ for the scalar cell average. Each denominator $|k+2\pi l|^2$ is at least $4\pi^2j/9$. Thus $L_s(k)^{-1}\le1/6+9/(4\pi^2j)$, and the bound $H_g\ge L_s^2 H_W$ yields

$$
\sigma^2\le\frac1{81}
\sum_{\substack{j=1,2,3\\\text{nonzero transverse axes counted}}}
 \binom3j\,\frac{2^j}{3j}
 \left(\frac16+\frac{9}{4\pi^2j}\right)^2 .
$$

For the Wilson Hessian itself the same calculation gives $(6/3+12/6+8/9)/81=44/729$. Finally, Cauchy–Binet writes $\det(\bar u^T\bar u)$ as the sum of four squared three-row determinants. For each minor the only surviving Gaussian terms pair each permutation with itself. Its mean is $3!(\sigma^2/V_c)^3$. Multiplication by $4$ from the Pfaffian and by four minors gives the claimed coefficient $96(\sigma^2/V_c)^3$. [Position-space and combinatorial checks](vacuum_gauge_integral.py)

## 5. General prescribed coarse fields to the same order in the coupling

Fix arbitrary real coarse link logarithms $v$ on the finite lattice and prescribe $\pi U=\exp(gv)$ link by link. The limit in the proposition with both integrals taken on this fiber is

$$
\boxed{4\left[\det Q+2\nu e_2(Q)+6\nu^2\operatorname{tr}Q+24\nu^3\right],
\qquad Q=M^TM,\quad M=\bar v/3,\quad \nu=\sigma^2/V_c.}
$$

Here $\bar v$ is the $4$-by-$3$ matrix of coarse-site means, and $e_2(Q)=((\operatorname{tr}Q)^2-\operatorname{tr}(Q^2))/2$. In particular the coefficient at fixed coarse vacuum is the constant term of a polynomial determined by integrating the physical fine gauge modes.

To prove the limit, the forest gauge fixes the last link of each coarse edge to $\exp(gv)$ and leaves the other variables free as before. The loop of §1 bounds the distance of each tree-gauge fine link from the identity by $190\varepsilon/2+\max_e\|1-\exp(gv_e)\|$. Allow a fixed strict margin when choosing $\varepsilon$ in §2. For this fixed $v$ and sufficiently small $g$ all logarithms are still in the same sup-norm chart. Put $\tilde v=v$ on the last links of the coarse edges and zero elsewhere. A fine link logarithm is then $u+g\tilde v$ with $u$ supported on the free links. The first derivative bound for $F$ on that chart gives $\|F(u+g\tilde v)-F(u)\|\le Cg\|\tilde v\|_2$. The coercivity argument in §2 for the constrained vector $u$ works throughout the small chart. Hence $S_g[\exp(u+g\tilde v)]\ge c\|u\|_2^2-Cg^2\|\tilde v\|_2^2$ with $c>0$. This proves the same fixed-volume domination after rescaling.

The limiting Gaussian is the quadratic gauge measure conditioned on the linear edge sums $v$. Different coarse momenta decouple. Its zero-coarse-momentum constraints give the fine means as $\bar v/3$ minus the same line averages of the transverse fine field as in §4. Since the constant fine field has zero gauge Hessian, eliminating it leaves the centered transverse Gaussian on this cell unshifted. Thus the three columns of the fine mean are independent Gaussians with mean matrix $M$ and variance $\nu$ for each entry. For a fixed three-row determinant, expand its square by minors of the mean matrix. A term with a deterministic $r$-row, $r$-column minor survives only when the other copy has the same random rows, columns and permutation. Its expectation contributes $(3-r)!\nu^{3-r}$ times the squared deterministic minor. Each such minor occurs in $\binom{4-r}{3-r}$ full row triples. Summing the squared $r$-minors of $M$ gives the elementary symmetric polynomial $e_r(Q)$ by Cauchy–Binet. For $r=0,1,2,3$ the multipliers are $24\nu^3,6\nu^2,2\nu,1$. This proves the formula for all coarse momenta and colors at this leading order. [Twelve-variable polynomial replay](vacuum_gauge_integral.py)

## 6. Removing the fine spacing in the constrained Gaussian

The Fourier calculation in §4 extends to a straight coarse edge of $b$ fine links. Here $b\ge2$ is an integer and the measure in this paragraph is the free gauge Gaussian on the linear constrained quotient. Its one-color fine-mean variance is $\sigma_b^2/V_c$, with

$$
\sigma_b^2=\frac{1}{b^4}
\sum_{\substack{k\in(2\pi/b)(\mathbb Z/b\mathbb Z)^4,\ k_\mu=0,\ k\ne0\\
                 \text{one-cell Fourier momenta}}}
 \langle e^\mu,H_g(k)^+e^\mu\rangle .
$$

Indeed averaging the $b$ plane-wave phases along direction $\mu$ again gives exactly the projection $k_\mu=0$. The number of transverse dimensions is three. For $p$ in the transverse Brillouin zone $[-\pi,\pi]^3$ insert a zero in direction $\mu$ to obtain the four-momentum $k$. Then

$$
0<\lim_{b\to\infty} b\,\sigma_b^2
=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}
 \langle e^\mu,H_g(k)^+e^\mu\rangle\,\mathrm d^3p<\infty .
$$

On these transverse axes the inverse is smooth away from zero and, by the symbol estimate of §2, bounded above by $C/|p|^2$ near zero. For the normalized three-dimensional Riemann sum over $0<|p|<r$, group integer frequencies by the maximum of their absolute components. The shell at integer radius $j$ has $24j^2+2$ points, so the small-ball sum is bounded by $C(r+1/b)$. The small-ball integral is bounded by $Cr$. Outside the ball ordinary Riemann convergence applies. Positivity on any compact subregion away from zero gives strict positivity of the integral. This multiscale limit controls the Gaussian coefficient. The nonlinear estimates above concern a single three-to-one physical step. A corresponding multiscale estimate with the dynamical gluino is still required.
