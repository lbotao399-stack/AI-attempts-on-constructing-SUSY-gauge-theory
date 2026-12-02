# A curvature lower bound for the signed Wilson mass response

Wilson–Majorana B08/C14, [Issue 107][issue], input [4f135cc8][input]. Human operator Li Botao. OpenAI Codex calculation. The November massive-QCD regulator uses normalized Berezin insertions in its integrated gauge density. Its finite partition and gauge marginal appear in [`Regulator.Z`, `gaugeRate_complex`, and `partition`][qcd]. The [adjoint specialization][special] supplies the Wilson stencil. Here the mass derivatives act on the original signed one-Majorana partition with periodic space and antiperiodic time.

Use the canonical mass coordinate $\tau=\log x$, $x=1+m$, and write $V=N^4$ for the four-volume. On every sufficiently large admitted period $N$ at $\beta=4\log N$, uniformly for $|m|\le1/2592$,
$$
 \frac{1}{V}\partial_\tau^2\log Z_m
 =\frac{x^2\langle\Sigma;\Sigma\rangle_m-x\langle\Sigma\rangle_m}{V}
 >\frac1{16}.                                                        \tag{1}
$$
Here $\Sigma$ is the original integrated Majorana scalar, $\partial_m\log Z_m=-\langle\Sigma\rangle_m$. The semicolon inside the expectation denotes its connected two-insertion reading. The second term retains the mass-coordinate contact. The same lower bound, with a weak inequality in the sense of distributions, holds for the thermodynamic log pressure per site at every sufficiently large fixed stiffness.

## Curvature of the original transfer trace

On a spatial slice let $V_s=N^3$ and $W_s$ be the positive covariant spatial Wilson half-Laplacian in the [canonical transfer][transfer]. Write $w_j$ for its $6V_s$ one-particle eigenvalues with multiplicity. For a set $S$ of unoccupied modes the eigenvalue of the middle Fock multiplier is $\prod_{j\in S}(x+w_j)$. All occupation sectors, pair shears, the gauge convolution, and the Gauss projection occur in the positive transfer $T(x)$. At each fixed real $x_0>0$, Hölder's trace inequality gives
$$
 \log\operatorname{Tr}T(x)^N
 \ \ge\ N\log\operatorname{Tr}\big[T(x_0)^{N-1}T(x)\big]
       -(N-1)\log\operatorname{Tr}T(x_0)^N .
$$
Equality holds at $x=x_0$. Both sides are smooth there. Their first derivatives agree and the curvature on the left is at least that on the right in $\tau$.

The trace inside the logarithm on the right is a positive mixture of the complementary products with weights independent of $x$. To see this, write $T(x)=L^*G(x)L$ with the original mass-independent Gauss, convolution, spatial-weight and shear factors in $L$ and the middle multiplication in $G$. Expand the positive trace-class operator $LT(x_0)^{N-1}L^*$ in rank-one terms. At each spatial gauge field take the squared projections of each term's vector onto the occupation eigenspaces. This gives the claimed positive integration, including at degeneracies by a measurable eigenbasis. Normalize this mixture at $x_0$ by multiplying each weight by its complementary product and dividing by the trace. In the following formulas the expectation is only with respect to this one positive mixture.

The first logarithmic derivative of a complementary product is
$\sum_{\substack{j\in S\\\mathrm{unoccupied\ modes}}}x/(x+w_j)$.
Its second logarithmic derivative is
$\sum_{\substack{j\in S\\\mathrm{unoccupied\ modes}}}xw_j/(x+w_j)^2$.
The logarithm of the mixture has the mean second derivative plus the variance of the first derivative. At each gauge field the terms with $w_j\ge1/8$ retain at least $1/(8x+1)$ of their first derivatives. Each remaining first-derivative summand is at most one. Thus, if fewer than $V_s/2$ modes have $w_j<1/8$ on every field, the physical trace satisfies at every $x>0$
$$
 \frac{1}{V}\partial_\tau^2\log Z_m
 \ \ge\ \frac{1}{8x+1}
     \left(\frac{1}{V}\partial_\tau\log Z_m-\frac12\right).             \tag{2}
$$
The trace pairing is taken afresh at each $x_0$. This argument does not require a sign assumption on coefficients of the traced polynomial or on individual Pfaffians.

## Counting low spatial modes on every gauge field

The number below $1/8$ is at most $e^{1/2}\operatorname{Tr} e^{-4W_s}$. Expand the heat kernel in powers of the sum of the six parallel transports divided by two, retaining the factor $e^{-12}$. Each closed spatial walk gives a unitary product with absolute spin-color trace at most six. The scalar periodic walk sum diagonalizes in the three spatial lattice momenta, giving
$$
 \frac{1}{V_s}\operatorname{Tr}e^{-4W_s}
 \le 6\left(\frac{1}{N}\sum_{\substack{0\le k<N\\\mathrm{spatial\ momenta}}}
               e^{-4(1-\cos(2\pi k/N))}\right)^3.
$$
For signed representatives of the momentum labels, $1-\cos(2\pi k/N)\ge8k^2/N^2$. The decreasing Gaussian sum on each half-line is bounded by its integral after removing the zero mode. The one-dimensional mean is at most $1/N+\sqrt{\pi/32}<7/20$ for $N\ge36$. Consequently the fraction counted in units of $V_s$ is at most $6e^{1/2}(7/20)^3<1/2$. This proves (2) at every stiffness and every admitted period.

For $|m|\le1/2592$ the [finite signed-scalar comparison][pressure] gives $V^{-1}\partial_m\log Z_m>119/100$ at sufficiently large running periods, since the proved free lower bound strictly exceeds $119/100$ uniformly. Here $x\ge1-1/2592$ and $8x+1<10$. Hence
$$
 \frac{(1-1/2592)(119/100)-1/2}{10}>\frac1{16},
$$
proving (1). At sufficiently large fixed $\beta$ the same finite comparison holds for all sufficiently large $N$, since its uniform error is bounded by $C(\beta^{-1/8}+\sqrt{\epsilon_N})$ with $\epsilon_N\to0$. Subtract $\tau^2/32$ from each finite log pressure per site and take the fixed-stiffness thermodynamic limit of the resulting convex functions. This proves the distributional assertion including possible slope jumps.

On the running family, integration of (1) shows that the original logarithmic scalar slope per site increases by at least $(\tau_2-\tau_1)/16$ between any two masses with $\tau_2>\tau_1$ in the cap. The separated two-current Ward numerator in B08 involves different insertions. Its required negative sign remains open.

## Independent mass insertions on every time slice

For any real profile $f_i$ on the $N$ time slices, use bare mass $e^{\tau+u f_i}-1$ on slice $i$ in the original Berezin partition $Z(u)$. The original link integrations and the antiperiodic temporal seam enter the trace. At a homogeneous mass in the same cap, on all sufficiently large running periods,
$$
 \left.\partial_u^2\log Z(u)\right|_{u=0}
 \ \ge\ \frac{V_s}{16}\sum_{i\;\mathrm{time\ slices}} f_i^2 .           \tag{3}
$$
In particular (3) applies to a single slice, to every nonzero temporal Fourier frequency and to the constant mode. If $\Sigma_i$ is the spatially integrated scalar on slice $i$, the left side in the original normalization is
$$
 x^2\sum_{i,j\;\mathrm{time\ slice\ pairs}} f_i f_j\langle\Sigma_i;\Sigma_j\rangle_m
 -x\sum_{i\;\mathrm{time\ slices}} f_i^2\langle\Sigma_i\rangle_m .
$$

In the canonical Berezin factorization the diagonal mass term on slice $i$ enters only its own multiplier $G(e^{\tau+uf_i})$. The adjacent coherent overlaps, pair shears, and Gauss and gauge factors are independent of mass in this normalization. Multiplying the slice kernels in their cyclic order therefore gives $Z(u)=\operatorname{Tr}\prod_i T(e^{\tau+uf_i})$. The finite original real partition is strictly positive in a neighborhood of $u=0$ by continuity and $Z(0)>0$.

At $u=0$ let $G^{1/2}L=U T^{1/2}$ be the polar decomposition with partial isometry $U$. Denote by $M,H$ the diagonal first and second $\tau$ derivatives of $\log G$ in the occupation basis. They are the two sums in the curvature calculation above. Put $A=U^*MU$ and take all $T$ derivatives in $\tau$. Then
$$
 T'=T^{1/2}A T^{1/2},\qquad
 T''=T^{1/2}U^*(M^2+H)U T^{1/2}
 \ \ge\ T^{1/2}(A^2+U^*HU)T^{1/2}.
$$
Indeed $U^*M^2U-A^2=U^*M(I-UU^*)MU\ge0$. The low-mode count gives $H\ge(M-(V_s/2)I)/(8x+1)$ on every gauge fiber. Since $U^*U$ is the support projection of $T$, translation invariance of the uniform trace yields
$$
 \frac{\operatorname{Tr}(T^N U^*HU)}{Z_m}
 \ \ge\ \frac{N^{-1}\partial_\tau\log Z_m-V_s/2}{8x+1}
 \ >\ V_s/16 .
$$
This controls the equal-slice excess from $T''$. For slices of distinct cyclic separation $d$ the two $T'$ insertions give $\operatorname{Tr}(T^{N-d} A T^d A)$. After subtracting the product of means, replace $A$ in all these terms and in the equal-slice $A^2$ term by $A-(\operatorname{Tr}T^NA/Z_m)I$.

The resulting normalized cyclic matrix is positive semidefinite. In a transfer eigenbasis each unordered pair with eigenvalues $\lambda>\mu>0$ contributes the squared absolute value of the centered matrix entry times $\lambda^N/Z_m$ times the circulant with entries $r^d+r^{N-d}$, where $r=\mu/\lambda$. At frequency $\theta=2\pi k/N$ its eigenvalue is
$$
 \frac{(1-r^N)(1-r^2)}{1-2r\cos\theta+r^2}\ge0 .
$$
Equal positive eigenvalues give constant positive semidefinite matrices. Kernel modes can be omitted since $A$ acts on the support and centering preserves it. The eigenbasis sums converge absolutely by boundedness of $A$, trace class of $T^N$, and $\lambda^{N-d}\mu^d\le(1-d/N)\lambda^N+(d/N)\mu^N$. Adding the equal-slice excess proves (3). Its lower bound includes the diagonal contact and supplies a quantitative scalar insertion in the original signed hierarchy. The construction still requires separate estimates for separated supercurrent and mixing-current insertions.

## The bound for all local scalar sources

Let $f_i(\mathbf y)$ be any real function of the original time slice $i$ and spatial lattice site $\mathbf y$. On each site change the original bare mass to $x e^{u f_i(\mathbf y)}-1$. Write $\Sigma_{i,\mathbf y}$ for the corresponding local Majorana scalar, whose site sum is $\Sigma$. With the original signed expectation at homogeneous mass, the full local statement is
$$
 \begin{split}
 &x^2\sum_{i,\mathbf y,j,\mathbf z\;\mathrm{sites\ of\ both\ insertions}}
 f_i(\mathbf y)f_j(\mathbf z)
 \langle\Sigma_{i,\mathbf y};\Sigma_{j,\mathbf z}\rangle_m
 -x\sum_{i,\mathbf y\;\mathrm{sites}} f_i(\mathbf y)^2
                      \langle\Sigma_{i,\mathbf y}\rangle_m \\
 &\hspace{2em}\ge
 \frac{V^{-1}\partial_\tau\log Z_m-1/2}{8x+1}
           \sum_{i,\mathbf y\;\mathrm{sites}}f_i(\mathbf y)^2 .
 \end{split}                                                           \tag{4}
$$
The coefficient exceeds $1/16$ on the same sufficiently large running lattices. In particular the bound survives for tests with zero spatial and temporal mean.

On a single slice denote multiplication by the real profile by $f$. The one-particle matrix in the single-slice coherent Gaussian is now $B(u)=W_s+x e^{uf}$, and $B=B(0)$. All pair shears and temporal hops remain fixed. Introduce the two relative derivatives
$$
 D=B^{-1/2}xf B^{-1/2},\qquad Q=B^{-1/2}xf^2B^{-1/2}.
$$
On $k$ occupied modes, $\det B\,\wedge^k B^{-1}$ is identified by the fixed complementary-basis map with $\wedge^{6V_s-k}B^{\mathsf T}$ on the dual modes. This is the complementary-minor identity in the fixed oriented one-particle basis. In these hole coordinates the normalized middle $G(0)^{-1/2}G(u)G(0)^{-1/2}$ is the exterior power of $(B^{-1/2}B(u)B^{-1/2})^{\mathsf T}$. Write $\mathrm d\Gamma$ for the sum of a one-particle operator acting once on each exterior factor. The normalized first derivative is $\mathrm d\Gamma(D^{\mathsf T})$. The second derivative minus its first derivative squared is $\mathrm d\Gamma((Q-D^2)^{\mathsf T})$: differentiating two distinct factors cancels the corresponding terms in the square, in their original order. In particular
$$
 Q-D^2=xB^{-1/2}f\,W_s B^{-1} f B^{-1/2}\ge0 .
$$

Let $E$ be the spectral projection of $W_s$ below $1/8$. The heat-kernel walk bound above also holds on each diagonal block, before the spatial sum, because each scalar return probability is independent of its starting site. Thus $\operatorname{tr}_{\rm spin,color}E(\mathbf y,\mathbf y)<1/2$ for every gauge field and site. Functional calculus gives $W_s B^{-1}\ge(I-E)/(8x+1)$. For any positive one-particle operator, its sum on a hole sector is at most its full one-particle trace times the identity. Since $x B^{-1}\le I$,
$$
 \operatorname{Tr}(xB^{-1/2} f E f B^{-1/2})
 \le \operatorname{Tr}(E f^2)
 < \tfrac12\sum_{\mathbf y\;\mathrm{spatial\ sites}} f(\mathbf y)^2
$$
for nonzero $f$. The average of $\mathrm d\Gamma(Q^{\mathsf T})$ in the compressed one-slice pairing equals the response to a first insertion with profile $f^2$. Translation invariance and linearity give exactly $(V^{-1}\partial_\tau\log Z_m)\sum_{\mathbf y\;\mathrm{spatial\ sites}} f(\mathbf y)^2$. It follows that the mean equal-slice excess has the coefficient in (4) on every profile separately.

In the trace at distinct times the Hermitian compressed first insertions can now differ between slices. Center each by its own thermal mean. For a fixed pair of transfer eigenvectors write $z_i$ for the matrix element of that centered insertion at slice $i$. Taking the real part of the paired trace gives the previous circulant times $\operatorname{Re}(\overline z_i z_j)$. Its quadratic form is the sum of its quadratic forms on the real and imaginary parts of the sequence $z_i$, hence is nonnegative. Equal eigenvalues give squared sums, including the centered diagonal entries. Absolute convergence follows from the same weighted arithmetic-mean bound and the finite number of bounded insertions. Real diagonal site masses preserve the real-representation charge symmetry. Equivalently the Hermitian Wilson matrix retains its antiunitary Kramers pairing. Its determinant is nonnegative and the square of the oriented Pfaffian is this determinant in the original normalization. The Pfaffian is therefore real. The second derivative of its logarithm at the positive homogeneous partition is consequently real. Adding the equal-slice excess establishes (4).

## Simultaneous scalar matching on prescribed sites

For $k\ge1$ distinct fine sites let $s$ be the vector of local displacements in $\log(1+m)$ there. The other site masses stay fixed. Write $R=1/(64\sqrt{k})$ and $r=R^3/8192$. On the real Euclidean ball $\|s\|_2<r$, for sufficiently large running periods, the map from $s$ to the $k$ corresponding first derivatives of $\log Z(s)$ is one-to-one. Its image contains the open ball of radius $r/32$ around the readings at zero, and on its image its inverse has Lipschitz constant at most 32. The radii depend only on the number of specified sites.

Indeed the [complete local mass-source estimate, (14)–(16)][local] and the [all-slice scalar coefficient bound][allcuts] apply to the additive masses $x(e^{s_j}-1)$. Its one-site constant is $6/x$: each relative one-particle site insertion $B^{-1/2}\Pi_jB^{-1/2}$ has trace at most $6/x$ since $B\ge xI$. This is the sole mass lower bound in the exterior coefficient estimate and the cyclic trace Hölder proof, so the same calculation applies to $x>0$ on the entire cap. Summing the absolute coefficients of all nonempty insertions gives
$$
 \left|\frac{Z(s)}{Z(0)}-1\right|
 \le \exp\!\left(6\sum_{j\;\mathrm{marked\ sites}}|e^{s_j}-1|\right)-1
 <\frac13,\qquad \|s\|_2\le R .
$$
Here each exponential increment is at most $2|s_j|$ in modulus and $12\sqrt{k}R=3/16$. The logarithm vanishing at zero has modulus less than one. For three unit Euclidean directions center a complex polydisc of three auxiliary radii $R/6$ at any $\|s\|_2\le R/2$. The mixed Cauchy estimate bounds the third derivative of this logarithm on these directions by $216/R^3$. Thus the operator norm of the Hessian change on the real ball of radius $r$ is at most $216/8192<1/32$. By (4) the real Hessian there is bounded below by $I/32$. Integrating on a straight segment proves injectivity and the inverse Lipschitz bound. For any claimed target in the open image ball, minimize $\log Z(s)$ minus the target's linear functional on the closed radius-$r$ ball. On its boundary the radial derivative is strictly positive by the integrated Hessian bound. The minimizer lies inside and attains the target.

In particular let $F(m)$ be the free Wilson pressure per site of [the signed comparison][pressure]. The $k$ unperturbed logarithmic scalar readings are all $V^{-1}\partial_\tau\log Z_m$. For fixed $k$, (5) and the finite-volume secants in the comparison put the vector with **all** readings prescribed to $xF'(m)$ inside this image at every sufficiently large running period, uniformly in the original cap mass and the site positions. At a displaced site the reading is the expectation of its local scalar multiplied by minus its new value of $1+m$. A local displacement may move that site beyond the nominal cap if the baseline is at an endpoint. The unique displacement within the stated source ball has norm at most
$$
 32\sqrt{k}\,\big|V^{-1}\partial_\tau\log Z_m-xF'(m)\big| .
$$
This is a finite-source matching result for the logarithmic scalar with its contact. The sites may be chosen at each cutoff. The construction of a single homogeneous critical gluino mass from the separated two-current Ward condition remains open.

[Exact curvature and contact checks](check_signed_scalar_susceptibility.py). Independent internal OpenAI Codex reviewer `transfer_review` checked the physical slice normalization, the contact with noncommuting spatial sources, the real cyclic covariance, both volume limits and the local inverse radii. The reviewer also tested the exterior-square derivative and distinct complex Hermitian insertions independently.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4f135cc83e92198809803d93a85d79bc4964ec9a
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L65-L85
[special]: november_qcd_source_review.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/team_20261124/b08/mass_convexity.md
[pressure]: signed_thermal_pressure_limit.md

[allcuts]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/shaoyang-verified-evidence-20261126/C14/c14_scalar_arbitrary_thermal_slices.md

[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
