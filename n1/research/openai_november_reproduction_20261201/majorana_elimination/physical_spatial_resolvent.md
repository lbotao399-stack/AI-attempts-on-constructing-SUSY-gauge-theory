# Divergence of the physical bare spatial covariant Laplacian edge

Li Botao, human operator. OpenAI Codex for [Issue 107][issue], Wilson–Majorana input [844ca473][input]. The November QCD [bare kinetic stencil][qcd] uses the neighboring covariant shifts in the current. Here $H=B_m-(1+m)I$ is their positive spatial half-Laplacian on one periodic slice in the original adjoint representation. Fix $3\mid N$, $N\ge36$, $V=N^3$, $\beta=4\log N$, and the entire original real mass cap. The slice probability is the normalized temporal-antiperiodic signed theory. For each fixed $A>0$ there is $c_A>0$ such that uniformly in mass for sufficiently large $N$,
$$
 \Pr\{N^2\lambda_{\min}(H)\le A\}\le e^{-c_A V\log N}.                 \tag{1}
$$
For each fixed $q\ge1$, the unshifted inverse on the scale of the unit spatial box satisfies
$$
 \sup_{|m|\le1/2592}
 \left\langle\|(N^2 H)^{-1}\|_{\rm op}^q\right\rangle_m^{1/q}
   \le C_q\beta^{-4/5}
 \quad(N\text{ sufficiently large}).                                   \tag{2}
$$
The zero set of $H$ is slice-null by the [finite-volume edge proof](finite_cutoff_magnetic_edge.md). The inverse here acts on one-particle spatial colors. The four-dimensional Wilson–Majorana matrix and the interacting mass measured by the Ward fit require separate estimates.

## Cost of comparing the positive slice to product Haar measure

Use $T=M_g K M_g$ and the evaluation $B_U$ at a spatial configuration $U$ as in the [physical density formula](finite_cutoff_magnetic_edge.md). The [canonical normalization][pressure] gives $M_g^2=e^{-\beta E_s}F$, with $E_s$ the sum of the spatial plaquette defects and $e^{-CV}I\le F\le e^{CV}I$. The Fock dimension is $2^{6V}$. The one-bond Wilson kernel is $k_{\beta}(g)=e^{-\beta(1-\operatorname{tr}g/2)}$; write $z_{\beta}$ for its normalized Haar integral. Haar radial integration on $SU(2)$ gives $z_{\beta}\le C\beta^{-3/2}$ and the ball of quaternion angle $\beta^{-1/2}$ has Haar volume at least $c\beta^{-3/2}$. The first bound follows by $1-\cos\theta\ge 2\theta^2/\pi^2$, $\sin\theta\le\theta$ in the Haar density $2\sin^2\theta/\pi$; the second uses $\sin\theta\ge 2\theta/\pi$ inside the ball.

Let $S$ be the saturation under spatial gauge transformations of the product of these balls over all $3V$ links. On $S$, $E_s\le CV/\beta$, by the triangle inequality around each four-link plaquette. Use the invariant trial $M_g^{-1}{\bf1}_S\Omega$ with constant Fock vacuum $\Omega$. Its squared norm is at most $e^{CV}|S|$ in Haar measure. For each $U\in S$, choose a gauge translate of the product ball containing $U$. For $U'$ in that same translate the kernel $K(U,U')$ is at least $e^{-CV}$ by simultaneous gauge covariance and the one-link angle difference at most $2\beta^{-1/2}$. This translate has volume at least $e^{-CV}\beta^{-9V/2}$. Integrate over $U'$ first, then over $U\in S$. The Rayleigh quotient gives for the largest eigenvalue on the physical Hilbert space
$$
 \lambda_{\rm top}\ge e^{-CV}\beta^{-9V/2}.                               \tag{3}
$$

Let $P$ denote the Gauss projection. Since $M_g$ commutes with $P$, the squared Hilbert–Schmidt norm of $B_U$ is bounded by $e^{CV}$ times the trace of the Fock-fiber diagonal of $K P K$. Indeed evaluation after one $K$ is a bounded map into the finite fiber, and the middle multiplication satisfies $P M_g^2 P\le e^{CV}P$. The one-link kernel of $K^2$ is $k_{\beta}*k_{\beta}$, nonnegative with supremum at most $z_{2\beta}$ and Haar integral $z_{\beta}^2$. On the diagonal of $K^2P$, integrate the site gauge transformations with normalized Haar measure. Each link factor evaluates that convolution at the difference of $U$ and its gauge transform. Take the absolute Fock character bound $2^{6V}$. Bound the $2V+1$ off-tree link factors by $z_{2\beta}$. On a spatial spanning tree integrate site variables from the leaves inward, obtaining $z_\beta^2$ for each of the remaining $V-1$ factors. Thus
$$
 \|B_U\|_{\rm HS}^2\le e^{CV}\beta^{-6V+3/2},\qquad
 p_{N,m}(U)\le e^{CV}\beta^{3V+3/2}.                                    \tag{4}
$$
For the second inequality bound the numerator of the physical diagonal density by $\lambda_{\rm top}^{N-2}\|B_U\|_{\rm HS}^2$ and its denominator by $Z_N\ge\lambda_{\rm top}^N$. Both use the same canonical normalization. This bound concerns the full slice density against product Haar measure.

## A low spatial mode constrains many independent plaquettes

Suppose $\lambda_{\min}(H)\le y/N^2$ for $0<y\le A$. Let $\psi$ be a real normalized vector for the lowest eigenvalue and set $g(x)=|\psi(x)|$ on the $V$ sites. The scalar half-Laplacian energy of $g$ is at most $y/N^2$: the reverse triangle inequality holds across every orthogonal covariant shift. Project $g$ onto the scalar Fourier frequencies with half-Laplacian eigenvalue at most $16(1+A)/N^2$. The squared norm discarded is at most $1/16$. Centered frequency indices $j$ have $1-\cos(2\pi j/N)\ge8j^2/N^2$, so the rank is at most $C(1+A)^{3/2}$. With normalized plane waves the pointwise norm of the projected function is at most the square root of this rank divided by $\sqrt V$. On the sites with $g\ge1/(2\sqrt V)$ the norm of $g$ is at least $\sqrt3/2$, hence the norm of its projection restricted to these sites exceeds $1/2$. There are at least $s V$ such sites for $s=c(1+A)^{-3/2}$ with an absolute small $c>0$.

At each site consider the two unit plaquette loops in the positive-positive and negative-negative quadrants of axes 1 and 2, both based there. They have disjoint bonds. Let the local energy be the sum of the eight squared covariant differences on these loops. The sum over all sites is at most $C y/N^2$ by bounded bond multiplicity. At least $sV/2$ of the above sites have local energy at most $C y/(s V N^2)$. At each such site normalize $\psi$ in its local color to a unit vector. Cauchy–Schwarz along each four-link loop shows that both holonomies move this vector by at most $C\sqrt{y/(sN^2)}$.

At least one of the nine residue pairs for the first two coordinates modulo three contains at least $sV/18$ such sites. Within one class the tested patches have disjoint links, including across the periodic seam. At one predetermined site the two holonomies under product Haar are independent Haar. A radius-$r$ net on $S^2$ has size at most $C/r^2$. Each fixed direction is moved within $3r$ by one Haar holonomy with probability at most $Cr^2$. Hence two independent holonomies admitting a common direction with displacements at most $r$ have probability at most $Cr^2$. Take $k=\lfloor sV/18\rfloor$ disjoint sites in one residue class. Summing over sets costs at most $9\binom Vk\le9(eV/k)^k$. When $sV\ge36$ and the base below is small, (4) consequently yields
$$
 \Pr\{N^2\lambda_{\min}(H)\le y\}
 \le e^{CV}\beta^{3V+3/2}
     \left(\frac{Cy}{s^2 N^2}\right)^{c s V},
 \qquad 0<y\le A .                                                       \tag{5}
$$
No independence under the signed thermal state is used. The positive slice density comparison is applied once, after counting the Haar events. For fixed $A$ and $y=A$ this proves (1).

## Repeated physical slice and a comparison at nearby stiffness

For a slice event use its gauge-invariant multiplication projector $Q$. Schatten Hölder on $T^{N-1}(T^{1/2}QT^{1/2})$ bounds its one-slice probability by $[\operatorname{Tr}((QTQ)^N)/Z_N]^{1/N}$. The latter numerator inserts this event on every time slice in the original signed integral. This permits a stronger bound for growing $A$.

Let $E$ denote the sum of all four-dimensional plaquette defects and $P_m$ the oriented Pfaffian. The [clipped singular-value comparison and signed pressure](endpoint_pfaffian_pressure.md) give, on each field including singular ones,
$$
 \log |P_m| -\log P_m(I)
 \le C\beta^{-1/5}(NV+\beta E).
$$
Indeed take tree side $\lfloor\beta^{1/4}\rfloor$ in the trace-norm comparison and clipping radius $\beta^{-1/20}$. Dividing by $NV$ costs at most $C[\beta^{-1/5}+\beta^{3/10}\sqrt{E/(NV)}]$ including the flat clipping loss, and $2\sqrt{\beta E/(NV)}\le1+\beta E/(NV)$. The signed denominator at stiffness $\beta$ is at least $P_m(I)Z_{\rm g}(\beta)\exp[-C NV(\beta^{-1/5}+1/N)]$. Set $b=\beta-C\beta^{4/5}$ in the pure comparison for the numerator. For all sufficiently large $N$, $b\ge\beta/2$, and
$$
 \log [Z_{\rm g}(b)/Z_{\rm g}(\beta)]\le C NV\beta^{-1/5}.
$$
In fact the half-stiffness [pure pressure ratio][pure] and Jensen give mean pure energy at most $C NV/u$ for $\beta/2\le u\le\beta$. Integrate in $u$ from $b$ to $\beta$. Thus, after the $N$th root, the comparison to the probability of the repeated event in pure Wilson theory at $b$ costs $\exp[C V(\beta^{-1/5}+1/N)]$.

On each slice the eigenvalue event implies at least $k$ of the disjoint plaquette pairs identified above, for some residue class. For specified sites choose one private link in each of the two loops, also distinct across all slices. With all other links fixed the pure one-link density on the quaternion sphere is proportional to $e^{b u\cdot h}$ with staple vector $u$ of length at most six and Haar variable $h\in S^3$. Relative to Haar it is bounded by $C(1+b|u|)^{3/2}$ by integrating over a ball of angle $(1+b|u|)^{-1/2}$ around its maximum. The same bound holds when conditioning on a subset of the remaining variables by taking conditional expectations. Hence the joint conditional law for the $2kN$ private links is bounded above by $(C\beta^{3/2})^{2kN}$ times product Haar, including when the other links are fixed. In that product measure the selected loop holonomies are independent Haar since each contains its own private link once. The common-direction and subset counts of the previous calculation now apply at each time. Taking the $N$th root yields for the same $s=c(1+A)^{-3/2}$ and small base
$$
 \Pr\{N^2\lambda_{\min}(H)\le y\}
 \le e^{C V(\beta^{-1/5}+1/N)}
       \left(\frac{C\beta^3 y}{s^2N^2}\right)^{c s V},
           \qquad 0<y\le A .                                             \tag{6}
$$
The constant factor for the nine classes is absorbed here since $sV\ge36$. All slice and path probabilities in the conclusion use the original theory.

## Inverse moments and the signed Ward rows

Put $A_N=\eta\beta^{4/5}$ with a sufficiently small fixed $\eta>0$. In (6) with $y=A=A_N$, the logarithm of the base is at most $-\log N$ for large $N$. The magnitude gained in the exponent is at least $c\eta^{-3/2}V\beta^{-1/5}$ since $\log N=\beta/4$. Choosing $\eta$ small pays the positive cost in (6) and leaves
$$
 \Pr\{N^2\lambda_{\min}(H)\le A_N\}\le e^{-c V\beta^{-1/5}} .
$$
Separately, (5) with $A=1$ gives at most $e^{-c V\log N} y^{c' V}$ for every $0<y\le1$. Write $X=N^2\lambda_{\min}(H)$. Integrating $q y^{-q-1}\Pr(X\le y)$ on $(0,1)$, $(1,A_N)$ and $(A_N,\infty)$ gives
$$
 \langle X^{-q}\rangle_m\le
 \frac{q e^{-cV\log N}}{c'V-q}+ e^{-c V\beta^{-1/5}}+A_N^{-q}
$$
once $c'V>q$ and $A_N>1$. This proves (2).

The positive magnetic source mass of $[0,A/N^2]$ is at most $C\beta$ times the probability in (1), since the full clover norm squared is at most $C V$ and $B_m^{-1}\le(1-1/2592)^{-1}I$. Thus each of the two original signed centered magnetic/full-current readings on this band, in units $\sqrt{G_+/(\beta t)}$ at $t=N/3$, is bounded by $e^{-c'_A N^3\log N}$ for sufficiently large $N$ by the [joint density estimate](magnetic_filtered_ward.md). This excludes a contribution of that size or larger from physically bounded *bare covariant spatial eigenvalues*. The estimate leaves the sign of the remaining spectrum and the independent full-current coefficients in the Ward determinant open.

## The unshifted spatial Green kernel at fixed lattice offsets

At sites $x,y$ write $(H^{-1})_{xy}$ for its original $3$-color block and carry the color index back along a fixed spatial path from $x$ to $y$ with adjoint transporter $U_{yx}$. At every fixed displacement, uniformly on the cap, in every fixed thermal $L^q$ one has
$$
 (H^{-1})_{xy} U_{yx}\ \longrightarrow\
 I_3\int_{[-\pi,\pi]^3}
     \frac{e^{ik\cdot(x-y)}}{\sum_{i=1}^3 (1-\cos k_i)}
                                  \frac{d^3k}{(2\pi)^3}.                 \tag{7}
$$
Indeed the heat kernel $e^{-uH}$ is the Poisson series over spatial nearest-neighbor walks with rate three and a uniform choice among six steps. Every transported summand has norm at most its scalar random-walk coefficient. For bounded $u$ the Poisson tail is uniform, so only finitely many rooted holonomies are needed to any prescribed accuracy. Each fixed contractible loop tends to identity in thermal $L^q$ by a finite plaquette filling and the [spatial mean defect](endpoint_maxwell_ward.md). Thus the rooted kernel tends to the scalar infinite-lattice heat kernel times $I_3$ at each bounded $u$; at a fixed length the torus and infinite walks agree for large $N$.

The periodic scalar diagonal is bounded by $C[(1+u)^{-3/2}+N^{-3}]$ by its Fourier sum and the centered-frequency quadratic lower bound used above. It dominates every matrix block in norm by the walk estimate. For $u\ge N^2$, the spectral inequality
$e^{-uH}\preceq e^{-(u-N^2)\lambda_{\min}(H)} e^{-N^2 H}$
gives a bound $C N^{-3}e^{-(u-N^2)\lambda_{\min}(H)}$ on each diagonal block and then on the off-diagonal blocks by positivity. Integrating from $N^2$ to infinity costs at most $C N^{-1}X^{-1}$, controlled by (2). Between fixed $R\ge1$ and $N^2$ the cost is at most $C(R^{-1/2}+N^{-1})$. On $[0,R]$ use bounded-clock convergence and integrate, then send $R\to\infty$. The reciprocal spatial symbol in (7) is integrable in three dimensions. These estimates also cover displacements tending to infinity in torus distance: every finite walk then misses its endpoint, and the integrated tail is still uniform. Thus the block norms tend to zero there, even when the return path varies. Formula (7) concerns the massless spatial Green kernel at lattice resolution; (2) concerns the rescaled norm over the whole box.

At a fixed displacement and return path, the $L^q$ error in (7) is at most $C_q\beta^{-1/(4\max(2,q))}$ with a constant also depending on that path. To check the rate, put $\alpha=1/\max(2,q)$. The signed slice mean defect gives $\|\operatorname{Ad}U_P-I\|_{L^q}\le C_q\beta^{-\alpha}$ by the squared chord bound and boundedness. A closed contractible walk of length $n+d$, including the fixed return path of length $d$, is reduced by sorting its steps by coordinate and canceling inverse pairs. At most $(n+d)^2$ commutations are needed. Each contributes a unitary conjugate of one plaquette, so its rooted holonomy error in $L^q$ is at most $C_q(n+d)^2\beta^{-\alpha}$. Up to time $R=\beta^{\alpha/2}$ the Poisson tail for $n+d\ge N$ is exponentially small in $N$, both for possible winding and in comparing periodic scalar walks with the infinite walk. For the endpoint-constrained Poisson walk the sum of $(n+d)^2$ times its weights is at most $C_d(1+u)^2[(1+u)^{-3/2}+N^{-3}]$. For the factors $n(n-1)$ and $n$ this follows by shifting the Poisson index down by two or one and inserting two or one extra random-walk steps: the spatial convolution remains bounded by the ordinary diagonal heat kernel. The constant term uses that bound directly. Integration up to $R$ therefore costs $C\beta^{-\alpha}(1+R)^{3/2}$, the $N^{-3}$ part being smaller. The remaining integral costs $C R^{-1/2}+O_q(N^{-1})$ on both sides of (7) by the preceding estimates. Substitution of $R$ proves the claimed rate.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/844ca4735e8a564c964d1befba009deb2407b241
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/PCAC/Bare.lean#L43-L61
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
