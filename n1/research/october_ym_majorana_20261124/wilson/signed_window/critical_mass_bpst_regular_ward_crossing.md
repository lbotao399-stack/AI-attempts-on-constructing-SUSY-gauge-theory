# A regular Wilson link zero for every prescribed Ward-scale mass

Use the supersymmetric BPST doublet and the [original separated clover sources](critical_mass_bpst_ward_sources.md) at $m=-\delta$, $N\delta\to\infty$, $\delta\to0$. Before the tiny exterior magnetic-link perturbation, its real Kramers eigenvalue $\lambda_N(c)$ in the central two-dimensional window, for $23/10\le c\le25/10$, satisfies

$$
 \frac{d\lambda_N}{dc}=-\zeta\frac{12\delta}{5c^2}+o(\delta)
$$

uniformly in $c$. Here the bare mass is fixed, $c$ changes the size of a physical fundamental gauge connection, $\epsilon=\sqrt{\delta/c}$ is the rescaled fine spacing, and $\zeta=\pm1$ is the common continuum zero-mode chirality. Thus for every prescribed mass on these sequences there is a regular Pfaffian link zero on which the separated Ward mass coefficient is nonzero. In particular the [weak-second-power hopping-current lower and infinite variance](critical_mass_ward_moment_threshold.md) can be realized at every such mass without deleting exceptional values.

**First Wilson correction in regular gauge.** Write $r=|y|$, $f=(1+r^2)^{-2}$ and $\psi(y)=fM\xi$ for a normalized supersymmetric zero spinor with $d=12/5$ from the [curvature compression](critical_mass_bpst_spectral_flow.md). On this zero mode $W\psi=8(1+r^2)^{-2}\psi$ pointwise, where $W=-\tfrac12\sum_\mu\nabla_\mu^2$. Because $y\cdot A=0$, $y\cdot\nabla\psi=(rf'/f)\psi$. The Clifford relations and $\mathcal D\psi=0$ give the exact formula

$$
 \mathcal D[g(r)(\gamma\cdot y)\psi]
   =[r g'+(4+2rf'/f)g]\psi .
$$

Take $g(r)=-(3r^2+7)/[5(1+r^2)]$. Direct differentiation gives $rg'+(4-8r^2/(1+r^2))g=d-8/(1+r^2)^2$. Thus $\phi=g(r)(\gamma\cdot y)\psi$ solves $\mathcal D\phi=-(W-d)\psi$ exactly. Its chirality is $-\zeta$ and its derivatives through every fixed order $j$ are $O_j((1+r)^{-3-j})$, so it belongs to $L^2$ with all these derivatives.

**Accuracy at one additional order.** Let $A_3=\tfrac16\sum_\mu \gamma_\mu\nabla_\mu^3$, the third coefficient of the centered Wilson hopping. For a Hermitian-eigenvalue target $l=\epsilon^2\zeta(d-c)$ the degree-three coefficient of the residual on $\psi+\epsilon\phi$ before left multiplication by $\gamma_5$ is

$$
 R_3(c)=A_3\psi+(W+d-2c)\phi .
$$

Indeed subtracting $l\gamma_5\phi$ at this order adds $(d-c)\phi$ to $(W-c)\phi$. Every term of $R_3(c)$ has chirality $-\zeta$, hence this $L^2$ vector is orthogonal to the full four-dimensional continuum kernel. The density-of-range argument in the doublet proof gives smooth compact second corrections $\omega(c)$ with $\|\mathcal D\omega(c)+R_3(c)\|_2$ arbitrarily small uniformly on the interval. Choose separate compact approximants for the constant and linear coefficients in $c$ and combine linearly.

Sample $\psi+\epsilon\phi+\epsilon^2\omega(c)$ with site amplitude $\epsilon^2$ and the same scale-independent fine-coordinate gauge cutoff as in the separated-source construction. Cut both explicit spinors inside a concentric fine radius comparable to $1/\delta$, at a fixed fraction strictly inside the connection plateau. In rescaled coordinates this radius is comparable to $L=1/\epsilon$, uniformly for the stated $c$. The new first-derivative errors before the target division have fine norms $O(\epsilon L^{-3})$ for $\psi$ and $O(\epsilon^2 L^{-2})$ for $\phi$. Scalar second-order and multiplication errors at the cutoff from the two spinors are at most $O(\epsilon^2 L^{-2}+\epsilon^3 L^{-1})$. These four errors are $O(\epsilon^4)$. For the third-order term the explicit spinors and their covariant derivatives have integrable squares; its omitted tail tends to zero after division by $\epsilon^3$. The fine fourth-order Taylor remainders are $O_\omega(\epsilon^4)$ for each fixed set of compact approximants. These estimates follow from the unitary straight transports and the rescaled sampling bounds used in the doublet proof. Write $u$ for this sampled trial vector and $r_N=(H-l)u$, with $H=\gamma_5D_{-\delta}$. One may choose the compact approximants on successively slower refinement thresholds, independently of $c$, so that

$$
 \|r_N\|=o(\epsilon^3),\qquad
 \|\partial_c r_N\|=o(\epsilon^2),\qquad \|\partial_c u\|=O(1),\quad\|u\|\to1 .             \tag{1}
$$

For the differentiated bound, $\partial_c y=-y/(2c)$ at a fixed fine site and $\partial_c\epsilon=-\epsilon/(2c)$. The fixed-coordinate cutoff has zero derivative there. The explicit spinors and each of their dilation derivatives $y\cdot\partial_y$ have the same decay bounds as before. Differentiating each unit straight transport in the Taylor remainder is bounded by the regular potential and its dilation derivative along the fixed-length segment; the BPST rational expressions and their fixed derivatives obey the same spatial decay after dilation. The color transition between regular and singular frames depends only on direction and has zero dilation derivative. For each fixed compact approximation the differentiated coefficient of the third-order residual need only be bounded in the sampled $L^2$ norm, since it is multiplied by $\epsilon^3$ and the desired derivative bound is $o(\epsilon^2)$. Its $c$ derivative includes the smooth compact approximant's dilation derivative. Both that bound and the differentiated fourth-order remainder may enter the increasing thresholds. For instance, at the $j$th approximation require their fixed bounds times $\epsilon$ to be at most $1/j$ on every later refinement before advancing $j$. The same choice keeps $\epsilon^2\omega$ and its size derivative negligible in the trial norm. This proves (1) without differentiating a choice of eigenvector.

**Derivative of the true eigenvalue.** Denote by $P(c)$ the spectral projection onto the actual isolated Kramers plane. Its distance from the outside spectrum is at least a fixed multiple of $\epsilon^2$ uniformly by the doublet calculation. Varying the fixed-mass fine links gives $\|\partial_cH\|\le C\epsilon$: the fine potential is $\epsilon A(\epsilon(x-x_0))$, whose derivative is bounded by $C\epsilon$ in its respective frames, also after the fixed exterior cutoff. The Riesz projection derivative on a local circle of size proportional to this spectral gap therefore costs at most $C/\epsilon$. By the spectral theorem $\|(I-P)u\|\le C\epsilon^{-2}\|r_N\|=o(\epsilon)$. Quaternionic symmetry gives exactly one real scalar $\lambda_N(c)$ on the plane, so

$$
     (\lambda_N-l)\|Pu\|^2=\langle Pu,r_N\rangle .
$$

The denominator tends uniformly to one, its derivative is $O(\epsilon^{-1})$, and $|\lambda_N-l|=o(\epsilon^3)$. Differentiating the right side costs at most $O(\epsilon^{-1})\|r_N\|+O(1)\|\partial_c r_N\|=o(\epsilon^2)$ by (1). Thus $\lambda_N'=l'+o(\epsilon^2)$. Since $l=\zeta\delta(d/c-1)$ at fixed bare mass, the displayed derivative follows.

The two endpoints have opposite signs of this eigenvalue and its derivative has a strict common sign for all large cutoffs, giving a unique simple gauge-size crossing on the original family. The Pfaffian is the Kramers eigenvalue times a nonvanishing smooth factor there. For each such fixed cutoff the arbitrarily small exterior link perturbation used to activate the original magnetic spectator can now be chosen using the ordinary implicit function theorem. The size retunes to a regular zero with the nonzero full mass column, and $\partial_cP_m\ne0$ persists. Since the size parameter changes only the genuine fundamental links, its derivative is a finite real linear combination of their invariant generator derivatives. At least one $X_eP_m$ is nonzero on this physical link fiber. The resulting local hopping-current tail and both-sign divergence of its second moment follow from the Haar argument there at the same prescribed $m$. Gauge integration of the unprojected two-field coefficient still uses the finite signed first moment.
