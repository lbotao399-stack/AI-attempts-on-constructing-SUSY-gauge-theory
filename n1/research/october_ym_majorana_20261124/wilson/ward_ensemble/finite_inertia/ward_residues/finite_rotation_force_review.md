# Finite physical link rotations at a bare Pfaffian zero

Fix an unfrozen link in the thermal Wilson–Majorana lattice, with the six-plaquette staple and the [bare single-link degree bound][force]. Rotate it on the left by $\exp(-i\varepsilon\sigma_i/2)$ for a fixed Pauli matrix $\sigma_i$. The fundamental angular displacement has magnitude $\delta=|\varepsilon|/2$. Let $\mu$ be the probability proportional to the positive Wilson weight times the absolute charge-normalized Pfaffian, and let $\mu_\varepsilon$ be its image under the rotation. For any two probabilities the squared Hellinger distance here is the integral of the squared difference of their square-root densities with respect to a common dominating measure.

Set $s=\delta\sqrt{1+6\beta}$, where $\beta$ is the Wilson stiffness. For $0<s\le1$ and every mass and volume with the stated staple, degree bound and positive normalization,
$$
 H^2(\mu,\mu_\varepsilon)\le C s^2[1+\log(1/s)],\qquad
 \Pr_\mu(\text{a proposed rotation changes sign})\le C s^2 .
 \tag{1}
$$
Both bounds hold after fixing the exterior links and the marked-link subgroup coset, whenever the resulting fiber has nonzero normalization. At the two certified $6^4$ masses $-3/4,-7/8$, at least one marked link direction has a strictly positive small-rotation coefficient for both observables.

### Uniform fiber bounds

Shift the fundamental angle $\theta$ to center the staple at zero. On each nonzero fiber the normalized density in ordinary angular length is
$$
 \rho(\theta)=Z^{-1}e^{T\cos\theta}|P(\theta)|,\quad
 0\le T\le6\beta,\quad
 |P(\theta)|=|a|\prod_{j=1}^{d}|e^{i\theta}-z_j|,\quad d\le8 .
$$
Here $P$ is the real bare Pfaffian on this circle, $Z$ normalizes its angular integral, and $z_j$ are the roots after clearing its Fourier powers. Define $h=(1+T)^{-1/2}$ and $D_j=|1-z_j|+h$. The [angular normalization and weak tail][force] give
$$
 Z\ge c e^T h |a|\prod_jD_j,\qquad
 \rho(\theta)\le C h^{-1}e^{-c\theta^2/h^2},\qquad
 \Pr_\rho(|P'/P|>y)\le\min(1,C h^{-2}y^{-2})
$$
on $-\pi\le\theta\le\pi$. In the second inequality, use $|e^{i\theta}-z_j|\le D_j(1+|\theta|/h)$ and absorb the fixed power into the Gaussian. Keeping one factor explicitly gives
$$
 \rho(\theta)\le C\,\frac{|e^{i\theta}-z_j|}{hD_j}.
$$
The arc where $|e^{i\theta}-z_j|\le r$ has length at most $2\pi r$ for $0<r\le1$, by the angular sine bound in the same proof. For $r>1$ its length is at most $2\pi$. Consequently
$$
 \Pr_\rho(|e^{i\theta}-z_j|\le2\delta)\le C\delta^2/(hD_j)
 \le C\delta^2/h^2.
 \tag{2}
$$

Suppose $0<\delta\le h$. Exclude starting angles for which the oriented segment from $\theta$ to $\theta+\delta$ comes within chord distance $\delta$ of any $z_j$. Both its endpoints are then within $2\delta$ of that root, since chord distance is bounded by arc length. For $\psi=\sqrt{\rho}$, the integral of $|\psi(\theta+\delta)-\psi(\theta)|^2$ over the excluded angles is at most $C\delta^2/h^2$ by (2), including the translated endpoint integral. On each remaining segment $|P'/P|\le d/\delta$, since the clearing monomial has zero real logarithmic derivative. The fundamental theorem of calculus, Cauchy–Schwarz and invariance of circular length give for the remaining integral the upper bound
$$
 \delta^2\!\int_{\{|P'/P|\le d/\delta\}}\!\!|\psi'|^2\,d\theta .
$$
In this integral $4|\psi'|^2=\rho\,|P'/P-T\sin\theta|^2$ away from the finitely many roots. The Gaussian bound gives $\mathbb E_\rho(T\sin\theta)^2\le CT^2h^2\le C h^{-2}$. Integrating the displayed weak tail up to $d/\delta$ bounds the truncated second moment of $P'/P$ by $C h^{-2}[1+\log(h/\delta)]$. For $d=0$ the polynomial term vanishes. Hence the squared Hellinger distance on the fiber is at most $C(\delta/h)^2[1+\log(h/\delta)]$. Negative displacements give the same distance by a change of variables.

Any strict sign change requires a real zero of $P$ on the segment. Equation (2) thus bounds its starting probability by $C(\delta/h)^2$; the probability of a sign change accepted by a symmetric Metropolis proposal with fixed displacements $\pm\delta$ is bounded by the same quantity. Both translated densities have the same exterior and coset marginal. Their squared Hellinger distance disintegrates as the mean of the squared fiber distances. Since $v^2[1+\log(1/v)]$ increases for $0<v\le1$, substituting $\delta/h\le s$ proves (1).

### The common infinitesimal coefficient

On each nonzero fiber let
$$
 A=\frac1Z
 \sum_{\substack{\theta_0\;\mathrm{simple\ angular\ zeros}\\0\le\theta_0<2\pi}}
       e^{T\cos\theta_0}|P'(\theta_0)|.
$$
At a root of order $k\ge1$ the density in $x=\theta-\theta_0$ equals $a(x)|x|^k$, with $a$ smooth and $a(0)>0$. The square root has square-integrable derivative there for $k\ge2$. At a simple root, subtract $\sqrt{a(0)}\sqrt{|x|}$ times a smooth cutoff equal to one near that root. The remainder again has square-integrable derivative, since $\sqrt{a(x)}-\sqrt{a(0)}=O(|x|)$. For any such remainder the $L^2$ norm of its shift difference is bounded by $\delta$ times the derivative norm. Cutoffs around different roots may have disjoint supports even after a sufficiently small shift on this fixed fiber.

On either side of a single square-root cusp the squared displacement integral, away from its crossing interval and up to a fixed radius $r>0$, is
$$
 \int_0^r(\sqrt{x+\delta}-\sqrt x)^2\,dx
 =\delta^2\int_0^{r/\delta}\frac{du}{(\sqrt{u+1}+\sqrt u)^2}.
$$
For $u\ge1$ the last integrand lies between $1/[4(u+1)]$ and $1/(4u)$. The crossing interval contributes $O(\delta^2)$, as do the cutoff collars. Thus the two sides together give coefficient $a(0)/2$ at $\delta^2\log(1/\delta)$. Cauchy–Schwarz bounds the cross term with the differentiable remainder by $O(\delta^2\sqrt{\log(1/\delta)})$.

For a $+\delta$ proposal, a simple crossing gives initial mass $\int_{-\delta}^{0}a(x)|x|\,dx$. Its accepted mass is
$$
 \int_{-\delta}^{0}\min\{a(x)|x|,a(x+\delta)|x+\delta|\}\,dx .
$$
After division by $\delta^2$, scaling $x$ by $\delta$ gives limits $a(0)/2$ and $a(0)/4$, respectively. A negative proposal gives the same limits. Odd roots of order $k\ge3$ cost $O(\delta^{k+1})$; even roots do not change sign. The Metropolis probability here is joint probability of proposing and accepting a sign change at stationarity, conditional on choosing the marked link and its axis.

Write $\overline A$ for the mean of $A$ under the original exterior and coset marginal. At fixed mass, finite volume and finite $\beta$, (1) supplies integrable bounds for the scaled fiber quantities as $\delta\downarrow0$, so dominated convergence gives
$$
 \lim_{\delta\downarrow0}\frac{H^2(\mu,\mu_{2\delta})}
          {\delta^2\log(1/\delta)}
 =\lim_{\delta\downarrow0}\frac{\Pr_\mu(\mathrm{proposed\ sign\ change})}{\delta^2}
 =2\lim_{\delta\downarrow0}\frac{\Pr_\mu(\mathrm{accepted\ sign\ change})}{\delta^2}
 =\frac{\overline A}{2}.
 \tag{3}
$$
The same coefficient determines the [angular force tail][force]. At a root of order $k$, $xP'/P\to k$. On a fixed fiber the density $a(x)|x|^k$ then gives $\lim_{y\to\infty} y^2\Pr_\rho(|P'/P|>y)=A$ by squeezing the two sides between intervals of radii $(k-\eta)/y$ and $(k+\eta)/y$ and letting $\eta\downarrow0$. Only simple roots contribute. The uniform weak bound permits averaging this limit; for the physical generator $X$ of $\varepsilon$ the factor $X=\pm\partial_\theta/2$ gives
$$
 \lim_{y\to\infty} y^2\Pr_\mu(|XP/P|>y)=\overline A/4.
$$
The [certified transverse zero][zero] persists as a simple angular zero on an open set of nearby exteriors and cosets by the implicit function theorem. Their marginal density is positive there, so $\overline A>0$ for that marked link and axis at each certified mass. The positive coefficient in (3) may depend on the finite ensemble. If a proposal first chooses the marked link and axis with a fixed probability, the contribution of these choices to the unconditional sign-change probability includes that factor.

For any common normalized October gauge kernel $K$, Cauchy–Schwarz applied conditionally gives $H^2(K\mu,K\mu_\varepsilon)\le H^2(\mu,\mu_\varepsilon)$. This bounds the outputs of the two incoming laws. An active rotation of a terminal link or of a fine variable at fixed output changes a different density.

[force]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9b2e8f4848c79719b73e729ae70890fe2370729e/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/ward_residues/local_fermion_force.md
[zero]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9b2e8f4848c79719b73e729ae70890fe2370729e/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/ward_residues/ward_resultant_scope_review.md
