# Simultaneous scalar and spatial gauge measurements on the signed law

Wilson–Majorana B08/C14, [Issue 107][issue], input [a2042416][input]. Human operator Li Botao. OpenAI Codex calculation. The [November chiral target][chiral] requires the matter and gauge readings on one history. The [November QCD finite partition][qcd] uses one normalization for all its insertions. Here the local logarithmic mass readings and a spatial Wilson plaquette reading can be fixed simultaneously in the original signed one-gluino ensemble, with source displacements tending to zero.

Use the original stiffness $\beta=4\log N$ on periods $3\mid N$, $N\ge36$, and write $x=1+m$ at homogeneous bare mass $|m|\le1/2592$. For a real profile $f_i$ on time slice $i$, vary the site masses to $x e^{u f_i}-1$. In the same partition $Z(u)$ insert $e^{u g_i}$ on each slice, where $g_i$ is any bounded real gauge-invariant function of that slice's spatial links. Uniformly throughout the cap, at all sufficiently large admitted periods,
$$
 \left.\partial_u^2\log Z(u)\right|_{u=0}
 \ \ge\ \frac1{16}\sum_{i,\mathbf y\;\mathrm{sites}} f_i(\mathbf y)^2 .    \tag{1}
$$
The second derivative includes the same-site scalar contact. The inequality holds for every choice of the spatial gauge test, including its scale and sign.

In the [single-slice derivative][scalar], the gauge mark multiplies the normalized hole operator by the scalar $e^{u g_i}$. Its first derivative gains $g_i I$. Its second derivative gains twice $g_i$ times the first mass derivative and $g_i^2 I$. Subtracting the square of the joint first derivative cancels both additions exactly, leaving the original positive local-mass excess. The compressed first insertions remain Hermitian, and the real cyclic covariance is positive semidefinite by the paired-transfer-eigenvalue calculation in the same proof. Summing the mass excess proves (1).

## Which spatial gauge directions have zero curvature?

With the masses fixed the kernel of the gauge Hessian consists precisely of the profiles for which **each** $g_i$ is constant almost everywhere in spatial product Haar measure. To see this, write the physical transfer in the [slice representation][slice] as $M_g K M_g$. Here $M_g$ is the positive, boundedly invertible spatial and Fock multiplication at this fixed cutoff and $K$ is Wilson convolution on the Gauss-invariant space. The positive Fourier blocks of $K$ make this transfer injective. Cyclically splitting its powers now inserts the scalar multiplications $g_i$ themselves. Equivalently the square-root factors $M_g K^{1/2}$ have trivial kernel and dense range there; their polar unitary carries the compressed first marks to $g_i$.

For distinct transfer eigenvalues the circulant in the [covariance proof][scalar] is strictly positive definite. Vanishing of the joint variance forces the matrix element of each $g_i$ between any two distinct eigenspaces to vanish. Hence every $g_i$ commutes with $M_g K M_g$, and therefore with $K$, because it commutes with $M_g$. Apply this commutator to the constant Gauss-invariant Fock vacuum. The equality says that each $g_i$ is fixed by Wilson convolution divided by its constant eigenvalue. The integral of $|g_i(U)-g_i(V)|^2$ against this normalized two-field kernel and product Haar is zero. The kernel on spatial links is strictly positive everywhere, so $g_i$ is constant almost everywhere. Conversely, constants add a linear term to the log partition. On a single chosen slice the gauge Hessian is simply ordinary covariance in its strictly positive spatial marginal.

On any finite-dimensional family independent modulo those constants, let $D$ be the gauge Hessian, $A$ the scalar Hessian on selected sites, and $C$ their mixed block at zero sources. The ordinary implicit function theorem permits keeping all the gauge readings fixed locally by adjusting the gauge sources. Minimizing the quadratic form in (1) over the gauge direction gives the actual scalar Jacobian at these fixed readings,
$$
 A-CD^{-1}C^{\mathsf T}\ \ge\ I/16.                                     \tag{2}
$$
The size of this neighborhood can depend on the gauge observables.

## A cutoff-independent joint inverse for one Wilson plaquette and fixed sites

On one spatial plaquette $P$ let $q_P=\operatorname{tr}_{\mathbf2} U_P/2$ be its original normalized trace. Use its Wilson factor $g=e^{-\beta(1-q_P)}$ as the measured observable, inserting $e^{hg}$ on this slice. Its unperturbed variance has a strictly positive limit. In fact the [signed one-slice Maxwell law (3)][maxwell] gives the limit of $\beta(1-q_P)$ as one quarter the sum of three independent squared standard real Gaussians. Each color has curvature variance $1/2$, from the momentum mean of $(y_i+y_j)/W$ in the source normalization. The event $q_P<0$ has probability tending to zero by the same one-face mean bound. On $q_P\ge0$, use $\beta(1-q_P)=\beta(1-q_P^2)/(1+q_P)$ and $q_P\to1$ in probability. Bounded convergence of the Laplace readings under weak convergence yields, uniformly over the cap,
$$
 \langle g\rangle_m\longrightarrow (2/3)^{3/2},\qquad
 \operatorname{Var}_m(g)\longrightarrow 2^{-3/2}-8/27>1/20 .             \tag{3}
$$

Choose any $k\ge1$ distinct scalar sites, including sites on the marked plaquette if desired. For the vector $s$ of their log-mass shifts and the single gauge source $h$, take the complex Euclidean ball of radius $R=1/(64\sqrt{k+1})$. The [complete scalar coefficient bound][local] gives
$$
 \left|Z(s,h)/Z(0,0)-1\right|
 \le \exp\!\left(|h|+6\sum_{j\;\mathrm{marked\ sites}}|e^{s_j}-1|\right)-1<1/3 .
$$
Indeed the gauge multiplication has norm at most one at each coefficient of $g^n$, commutes with the hole multiplier on its slice and costs $1/n!$ from its exponential. Sum the normalized bounds for all nonconstant coefficients using trace Hölder; the exponent is at most $13/64$. The analytic logarithm vanishing at the center has modulus less than one. The second derivative estimate by Cauchy on a complex line gives $\|A\|\le2/R^2$ at zero. In (2) $D=\operatorname{Var}_m(g)>1/20$ for sufficiently large $N$, so $\|D^{-1}C^{\mathsf T}\|^2\le40/R^2$. Completing the square gives a joint Hessian lower bound of $\mu I$ with $\mu=R^2/2048$: for a scalar direction $v$ and gauge direction $t$, use
$$
 \|v\|^2+t^2
 \le (1+80/R^2)\|v\|^2+2|t+D^{-1}C^{\mathsf T}v|^2 .
$$

As in the [scalar inverse proof][scalar], three Cauchy radii $R/6$ bound the third derivative by $216/R^3$ on the half-ball. On the real ball of radius $\rho=\mu R^3/512$ the Hessian therefore dominates $(\mu/2)I$. Its gradient is injective there with inverse Lipschitz constant $2/\mu$. Minimizing the pressure minus a real linear target on the closed source ball gives a solution for every target in the open ball of radius $\mu\rho/2$ about the baseline readings.

Let $F(m)$ be the free Wilson pressure per site in the [whole-cap scalar comparison][pressure]. For fixed $k$, the target consisting of $x F'(m)$ on all $k$ sites and $(2/3)^{3/2}$ on the plaquette lies inside this joint image at all sufficiently large running periods, uniformly in $m$ and in the positions. This follows from (3) and the finite signed slope estimate. The norm of the unique displacement in the source ball is bounded by $2/\mu$ times the Euclidean discrepancy of the unperturbed readings, which tends to zero. The plaquette source couples to one bounded Wilson factor. The physical coupling fit over RG scales and the homogeneous zero-supercurrent-mass condition still require their original estimates.

## A fixed pattern of spatial plaquettes

Choose any finite pattern of distinct spatial plaquettes in the same slice, each with one canonical orientation, and mark their Wilson factors separately. In the Maxwell limit their covariance matrix dominates $I/160$, independently of the number and shape of the chosen plaquettes. This also holds for the actual signed gauge block at sufficiently large $N$ for each fixed pattern. A common translation of the pattern has identical readings.

Let $\Pi$ be the orthogonal projection onto exact lattice curls in the [Maxwell law][maxwell], with $\Pi_{PP}=1/2$ for each plaquette. For one color the covariance of the two real rooted plaquette coordinates at $P,Q$ is $\Pi_{PQ}$ in the common frame, and the three color copies are independent. Integration of their joint Gaussian gives the covariance of the two Wilson factors as
$$
 H(4|\Pi_{PQ}|^2),\qquad
 H(z)=\frac{8}{27}\big[(1-z/9)^{-3/2}-1\big].
$$
Indeed the two-by-two determinant in one color is $(3/2)^2-\Pi_{PQ}^2$. Here $H(0)=0$, $0\le z\le1$, and convexity gives $0\le H(z)\le zH(1)$. The projection identity implies $4\sum_{Q\ne P\;\mathrm{plaquettes}}|\Pi_{PQ}|^2=1$ on the full four-dimensional lattice.

To bound the contribution omitted by a spatial row, take $P$ in plane $12$ and all translates of $Q$ in plane $01$. Write $d_j=e^{ip_j}-1$ at Brillouin momentum $p$, with $j$ a lattice axis. The Fourier projection on two-forms first contracts with the metric dual of $d$, then takes exterior multiplication by $d$, and divides by the squared norm of $d$. The squared modulus of the indicated entry is $|d_2d_0|^2/(\sum_{j\;\mathrm{axes}}|d_j|^2)^2$. By Parseval the corresponding sum with factor four is at least $4\cdot2\cdot2/256=1/16$, since the denominator is at most $16^2$ and the two independent one-dimensional momentum means of $|d_j|^2$ equal two. Plane $02$ supplies another $1/16$. The same bound holds after permuting spatial axes. Thus the absolute off-diagonal covariance row sum of any spatial pattern is at most $7H(1)/8$. The same diagonal and off-diagonal bounds hold for every finite principal submatrix. The real symmetric matrix is bounded below by $H(1)I/8>I/160$ by diagonal dominance. The finite-pattern moment convergence in (3), applied jointly on fixed paths and to bounded products, transfers this strict lower bound to the original signed marginal.

For $l\ge1$ marked plaquettes in this fixed pattern and $k$ scalar sites, use $R=1/(64\sqrt{k+l})$. In the complex-source estimate replace $|h|$ by the sum of the $l$ absolute gauge shifts. Its combined exponent is at most $12\sqrt{k+l}R$. The gauge block now satisfies $D\ge I/160$ and $\|D^{-1}C^{\mathsf T}\|^2\le320/R^2$ by (2). The same completed square gives a joint lower bound $\mu I$ with $\mu=R^2/16384$. With $\rho=\mu R^3/512$ the inverse and image bounds above follow. On these fixed plaquettes and any $k$ specified sites the Maxwell and free scalar values are therefore attained simultaneously, at one set of sources tending to zero. The period threshold may depend on the relative plaquette positions. This calculation fits local readings at the stated regulator and does not give an all-scale gauge trajectory.

[Exact covariance and inverse-constant checks](check_signed_scalar_gauge_matching.py). Independent internal OpenAI Codex reviewer `scope_review` checked the source normalization, the gauge kernel, the fixed-gauge Schur complement and the one-face inverse constants, and derived the multi-face lower bound.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a20424162f0752b6d9d3e92fa591f288c10a6eb9
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/SU5ExactJointTarget.lean#L88-L110
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L65-L85
[scalar]: signed_scalar_susceptibility.md
[pressure]: signed_thermal_pressure_limit.md
[maxwell]: endpoint_maxwell_ward.md
[slice]: finite_cutoff_magnetic_edge.md
[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
