# Rectangle transport in every physical color representation

Task 27, Wilson–Majorana B08, following `970fb05d94ac4d4f9ab425f48efd70874cf90d6e`. Li Botao, human operator. OpenAI Codex, calculation. Use the original signed functional with all-antiperiodic spin seams, stiffness $\beta>0$, and $|m|\le 1/2592$. Let $U_R$ be the oriented holonomy of a $w\times j$ coordinate rectangle with $1\le w,j<N$. Write $\chi_d$ for the character of the $d$-dimensional irreducible representation of $SU(2)$. For any finite family of transverse translates of that rectangle, with dimension $d_R$ on each translate, the bound is
$$
 \left\langle\prod_{R\;\mathrm{rectangles}}
            \frac{\chi_{d_R}(U_R)}{d_R}\right\rangle_m
 \ \ge\ \prod_{R\;\mathrm{rectangles}}
       \left[\frac{I_{d_R}(\beta)}{I_1(\beta)}\right]^{wj}.
 \tag{1}
$$
Here $I_d$ is the modified Bessel function. The two in-plane coordinates of each initial corner are the same. The transverse positions may coincide. The complete original fermion transfer enters both sides of the normalized expectation. [Fundamental rectangles and spin seams](running_mass_static_rectangles.md)

**One temporal slab.** In the Haar-orthonormal basis of characters indexed by the dimensions $p=1,2,\ldots$, multiplication by the fundamental half-trace $\cos\theta$ is the half-line adjacency matrix divided by two. Indeed $2\cos\theta\sin(p\theta)=\sin((p+1)\theta)+\sin((p-1)\theta)$, with zero at label zero. Thus the character matrix of multiplication by the Wilson kernel $e^{\beta\cos\theta}$ is the exponential of this generator. Its entry is
$$
 H_{pd}=\frac2\pi\int_0^\pi e^{\beta\cos\theta}\sin(p\theta)\sin(d\theta)\,d\theta
       = I_{|p-d|}(\beta)-I_{p+d}(\beta),\qquad H_{p1}=2p I_p(\beta)/\beta.
$$
On ordered pairs of strictly increasing dimension labels the generator of the exterior square moves one label to a nearest neighbor with coefficient $1/2$. A step onto the other label gives zero and no step can cross it. The power series of this bounded generator therefore has nonnegative entries for $\beta\ge0$. Its exponential is the exterior square of $H$, as is seen by differentiating the product on decomposable vectors. In particular $H_{11}H_{pd}\ge H_{1d}H_{p1}$ for $p,d>1$, with equality when either label is one.

On the $p$th Peter–Weyl space convolution by $e^{\beta\cos\theta}\chi_d/d$ has eigenvalue $H_{pd}/(pd)$. For the original convolution the eigenvalue is $H_{p1}/p$. Consequently the inserted convolution dominates $I_d(\beta)/I_1(\beta)$ times the original operator in positive-operator order. This applies directly to bounded convolution operators, including arbitrarily large Fourier labels. If several insertions use the same link, multiplication by any normalized character preserves inequalities between character coefficients: the tensor-product multiplicities are nonnegative. Iterating the coefficient inequality for the original kernel therefore gives the product of the individual constants on that link.

On distinct spatial links tensor the resulting positive convolution operators. Multiply on both sides by the square root of the original spatial Wilson and Fock densities, then restrict to the physical gauge space. Inserting the resulting single slab next to the positive power of the original thermal transfer preserves its trace lower bound. This yields (1) for unit faces in one time slab. [Signed transfer and original slab normalization](../signed_window/temporal_plaquette_transfer.md)

**Both side lengths.** At each open spatial path multiply by its unitary representation matrix divided by $\sqrt{d_R}$, with the two endpoint indices in the auxiliary static charge space. The tensor product of these maps is an isometry, since the Hilbert–Schmidt norm of each such matrix is one after division, even at coincident endpoints. Its intertwining property follows by telescoping the gauge transformations in each open path. The normalized mixed thermal trace with $j$ static slabs is the left side of (1). In temporal gauge the endpoint contractions give the characters, and the vertex projections restore the two temporal sides. [Original static trace](positive_mass_static_ribbon.md)

At zero temporal length the squared matrix elements of the isometry, weighted by the physical thermal probabilities, sum to one. At length $j$ they are multiplied by the $j$th power of the positive charged-to-physical eigenvalue ratio. Jensen gives the rectangle product at $(w,j)$ bounded below by the $j$th power of its value at $(w,1)$. Interchange the axes on the all-antiperiodic torus. The same calculation bounds the latter from below by the $w$th power of the unit-face value, which is strictly positive by the slab result. The argument keeps the full length $N-j$ of the complementary thermal arc.

**The adjoint path in the undivided source.** For the adjoint matrix of a single rectangle the squared operator distance to identity is $3(1-\chi_3(U_R)/3)$: the three eigenvalues are $1,e^{2i\theta},e^{-2i\theta}$. Its squared Hilbert–Schmidt distance is twice that value. On the even mesobox refinements and the strict negative running-mass strip use the [positive undivided cofactor envelope](../signed_window/critical_mass_subpole_signed_chessboard.md) $d\rho$ of the [seam comparison](running_mass_static_rectangles.md). In particular this includes $m=-12/(25\beta)$ for large $N$. Since the squared operator distance is at most four, the total variation cost is independent of the rectangle. The Bessel recurrence gives $1-I_3/I_1=4I_2/(\beta I_1)$, all functions evaluated at $\beta$. Hence
$$
 \int\|\operatorname{Ad}(U_R)-I\|_{\rm op}^2\,d\rho
 \le 3\big[1-(I_3/I_1)^{wj}\big]+C e^{-c'\beta^2}
 \le 12wj\,I_2/(\beta I_1)+C e^{-c'\beta^2}.
 \tag{2}
$$
For two open adjoint transports differing by this rectangular detour, unitarity identifies the operator norm of their difference with the norm in (2). In any undivided source coefficient of degree $2k$ with unit external rows, replacing one such transported row costs at most the square root of (2) times $(\int d\rho)^{1/2}$ in physical vacuum units after the original source-radius factor $(c/\beta)^k$. This follows pointwise by multilinearity and the complementary comass bound, then by Cauchy–Schwarz. The estimate includes singular Dirac matrices. For the product in (1), the observable one minus the product lies in $[0,2]$, so its transferred upper bound in this same envelope costs $Ce^{-c'\beta^2}$ independently of the number and dimensions of the labels.

For growing colors, $I_{p+1}/I_p$ is the mean of $x$ with density proportional to $e^{\beta x}(1-x^2)^{p-1/2}$ on $[-1,1]$, by the Bessel integral and derivative identity. In $y=1-x$, the density is the gamma density of shape $p+1/2$ and rate $\beta$ multiplied by the decreasing function $(2-y)_+^{p-1/2}$. Its mean of $y$ is therefore at most $(p+1/2)/\beta$, by the opposite-monotone covariance inequality. These adjacent Bessel ratios lie in $(0,1)$. Telescoping and Bernoulli's inequality give
$$
 1-\prod_{R\;\mathrm{rectangles}} (I_{d_R}/I_1)^{wj}
 \le \frac{wj}{2\beta}\sum_{R\;\mathrm{rectangles}}(d_R^2-1).
$$
The signed short-distance transport cost thus tends to zero whenever the right side does. The physical numerator compares electric and magnetic clover insertions at separation $N/3$; (1) bounds the displayed color transports there only at its stated area cost.

**Simultaneous small holonomies.** For a conjugacy ball $B$ of eigenangle at most $r/2$ about the identity, $0<r\le1$, use normalized Haar measure and the test $\mathbf1_B*\mathbf1_B/|B|$. It takes values in $[0,1]$, vanishes outside the angle-$r$ ball, and equals one at the identity. In normalized characters its coefficients are $|\int_B\chi_d|^2/|B|$. Their sum is one by Haar Parseval, so the series converges uniformly, also for integration against the finite signed measure. Apply (1) to the product of these tests and sum the nonnegative coefficients. This bounds the integrated product below by the product of the individual expectations under $wj$ independent single-link Wilson steps on $SU(2)$ for each rectangle.

Here is a scale-explicit consequence. For $d\le 1/r$, the character formula gives $\chi_d(\theta)\ge 2d/\pi$ throughout $B$. Its Haar volume is $2\int_0^{r/2}\sin^2\theta\,d\theta/\pi\ge r^3/(3\pi^3)$. For $d^2\le\beta/(wj)$ the preceding color bound gives $(I_d/I_1)^{wj}\ge1/2$. Dimension one always has coefficient $|B|$ and ratio one. Taking the integer part of $\min(1/r,\sqrt{\beta/(wj)})$ when it exceeds one and summing squared dimensions proves a one-rectangle lower bound
$$
 \frac{1}{36\pi^5}\min\{1,r^3\max(1,(\beta/(wj))^{3/2})\}.
$$
Indeed $\lfloor x\rfloor\ge x/2$ for $x\ge1$ and $\sum_{d=1}^D d^2\ge D^3/3$. For distinct radii take the product of these explicit bounds. Since the test is bounded by one, its integral transfers from all-antiperiodic signed vacuum to $d\rho$ with additive error $Ce^{-c'\beta^2}$ independent of the radii and number of rectangles. In this positive measure the resulting lower bound applies to the mass of the intersection of the angle constraints. The proof in signed vacuum itself bounds the integral of the displayed continuous tests.

[Exact half-line and tensor-product replay](check_character_rectangles.py) · [Independent AI scope review](character_rectangle_review.md)
