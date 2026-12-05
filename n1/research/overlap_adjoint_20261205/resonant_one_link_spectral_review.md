# The eight resonant modes under one spatial-link change

Issue #305, C14. Use the flat temporal field of [the local repair obstruction](thermal_exterior_local_repair_obstruction.md) on the thermal side-$N$ lattice. Change one spatial link from identity to $g=\exp(i\theta\,\mathbf n\cdot\boldsymbol\sigma)$ at the origin in direction $j$. Here $\mathbf n$ is a unit vector in fundamental Pauli coordinates. Use $D_0$ for the unperturbed massless overlap, $E$ for its orthogonal kernel projection, and $D_\#=D_0+E/N$. Write $p_\#=|\det D_\#|^{1/2}$. With absolute constants independent of the cutoff and of the real axis $\mathbf n$, the physical Pfaffian satisfies
$$
 \left|\frac{p(g)}{p_\#}-N^{-12}|\theta|^4 n_3^4\right|
 \le C N^{-12}|\theta|^5
 \qquad (|\theta|\le\theta_0).
 \tag{1}
$$
The limit here is small link angle; $N$ can vary throughout this estimate. The optional equatorial calculation below also proves a relative error bound away from the exact zeros.

### The compressed derivative

The adjoint temporal transporter acts on the two unit charged color vectors with eigenphases $\exp(\pm i\pi/N)$. The resonant waves in those colors have compensating temporal phases $\exp(\mp i\pi x_0/N)$, constant spatial dependence, and amplitude $N^{-2}$ at each site. All four spin components occur in each color. The neutral color has the ordinary antiperiodic temporal grid. In Fourier space the Wilson sign has an overlap zero precisely at zero effective momentum: writing $w(k)=\sum_\mu(1-\cos k_\mu)-1$, this requires all $\sin k_\mu=0$ and $w(k)<0$, which is only $k=0$. Thus the two charged waves span the entire eight-dimensional complex kernel. On this span the Wilson matrix equals $-\mathrm{chir}$.

On the marked forward hop, differentiation at $\theta=0$ inserts $i[\mathbf n\cdot\boldsymbol\sigma,\cdot]$; on the reverse hop the insertion is its negative. The spatially constant end values agree, so the plane-wave normalization at the two endpoints gives $N^{-4}$ in both matrix elements. In the ordered charged colors the compression of the forward adjoint generator is $i\,\mathrm{diag}(2n_3,-2n_3)$: the transverse Pauli commutators send the charged vectors to the neutral color. The forward/reverse spin factors in the mass-one Wilson stencil yield
$$
 -\tfrac12[(1-\gamma_j)-(1+\gamma_j)]=\gamma_j.
$$
Hence the compressed Wilson derivative is $\mathrm{chir}\,\gamma_j\,i\,\mathrm{diag}(2n_3,-2n_3)/N^4$, which flips chirality. Differentiating the Wilson spectral sign between its two eigenspaces on $E$ multiplies such a block by $(1-(-1))/(1-(-1))=1$. On equal-sign eigenspaces the derivative is zero. Multiplication by the original overlap factor $\mathrm{chir}/2$ therefore gives
$$
 E\dot D(0)E=\frac{i}{N^4}\gamma_j\,\mathrm{diag}(n_3,-n_3).
 \tag{2}
$$
This calculation uses the inverse backward transport. The adjoint generator contributes the factor two canceled by the original overlap factor one half.

### Schur determinant with uniform errors

Set $B=|D_\#|^{-1/2}$, so $BE=\sqrt N\,E$. For any unit site coordinate $e_x$, $\|B e_x\|^2\le\|D_\#^{-1}e_x\|\le C$. For the second inequality, the eight resonant Fourier modes contribute at most $C N^2/N^4$ to the squared norm. On a nonzero dyadic shell at effective momentum distance between $2^l/N$ and $2^{l+1}/N$ near zero, the least free singular value is bounded below by $c2^l/N$ and there are at most $C2^{4l}$ momenta. Its contribution is at most $C2^{2l}/N^2$, summable to the last shell. The gapped harmonic bands cost at most a constant. The same estimate applies to both shifted and unshifted color grids.

Both Wilson endpoint resolvents along the positive spectral contour have uniform exponential kernels by conjugation with a small fixed exponential distance weight. Resolvent differentiation on the single marked link gives a uniform double-ended exponential bound on $\dot D(0)$ and the second-order Taylor remainder divided by $\theta^2$. Indeed the first marked derivative of the Wilson matrix is supported at the two endpoints. Two derivatives give either one marked second derivative or two first derivatives with a bounded intervening Wilson resolvent. Consequently $D(g)-D_0$ has site-block bounds $C|\theta| e^{-\mu d_N(x,S)-\mu d_N(y,S)}$, with $S$ the two endpoints; its remainder after subtracting $\theta\dot D(0)$ satisfies the same bound with $C|\theta|^2$.

Consider $M=B D(g)B$ in $E\oplus E^\perp$. Its complementary diagonal block is a unitary on $E^\perp$ plus a trace-class error of norm at most $C|\theta|$, by the site column bounds and the two exponentials. For small $|\theta|$ it is uniformly invertible, and its determinant modulus is between $e^{-C|\theta|}$ and $e^{C|\theta|}$ (factor out the unitary and use the convergent log series in trace norm). The two off-diagonal blocks are bounded by $C|\theta|N^{-3/2}$: on the resonant side the amplitude is $N^{-2}$ and the half-inverse gives $\sqrt N$; on the complementary side each weighted site column has bounded norm. For the resonant block the Taylor remainder is at most $C\theta^2N^{-3}$ using both endpoint amplitudes and the two factors $\sqrt N$.

The Schur complement on $E$ consequently equals
$$
 N^{-3}\theta\left[i\gamma_j\,\mathrm{diag}(n_3,-n_3)+K\right],
 \qquad \|K\|\le C|\theta|.
$$
All eight singular values in brackets lie between $(|n_3|-C|\theta|)_+$ and $|n_3|+C|\theta|$ by singular-value min–max. The square root of their product lies between the fourth powers of these bounds. Finally $|\det M|^{1/2}=p(g)/p_\#$, and the complementary determinant gives its factor $1+O(|\theta|)$. This proves (1), including its uniform absolute error at transverse color.

### Exact equatorial zeros and relative refinement

A constant color conjugation about the third Pauli axis lets us put $\mathbf n=(\sqrt{1-u^2},0,u)$ for real $u=n_3$ near zero. At $u=0$, transport the unit color vector parallel to $\sigma_1$ at the marked time slice covariantly around the thermal direction, and make the section spatially constant. The full temporal adjoint holonomy rotates this equatorial vector to its negative, giving precisely the antiperiodic spin sign. The changed spatial transport and its reverse fix its value at the two marked endpoints. Thus every covariant shift and its inverse fixes this section times any constant spinor. The resulting four-dimensional subspace $W$ lies in $\ker D(g)$ for *every* real $\theta$ at $u=0$. Normality also gives $D(g)^*W=0$. The sections are independent of $\theta$ and their preassigned coordinates can be chosen orthonormal. This already proves $p(g)=0$ on the entire equator.

At $u=0$, both derivatives $\partial_u\operatorname{Ad}_g$ and $\partial_u\operatorname{Ad}_{g^{-1}}$ have zero matrix element from the color $\sigma_1$ back to itself. For either rotation its diagonal element there is exactly $1-(1-\cos(2\theta))u^2$ by the adjoint rotation through angle $2\theta$ about $\mathbf n$. Hence the $W,W$ compression of $\partial_u H$ vanishes. Since $H|_W=-\mathrm{chir}$ and $W$ reduces this Hermitian matrix, its two-band Riesz derivative gives zero for the $W,W$ compression of $\partial_u D$. For each fixed real $\theta$, the $W$ rows and columns of $D$ in this fixed basis vanish to at least first order in $u$, and their common block to at least second order. Dividing these four rows and four columns by $u$ produces a matrix analytic at zero. Thus $\det D$ vanishes to order at least eight in $u$. The analytic Pfaffian, whose square is $\det(CD)$, vanishes to order at least four, even if more zero modes are present.

To make the relative bound uniform, take a small fixed disc $|u|<r_1<1$ and its analytic square root branch $\sqrt{1-u^2}$ equal to one at zero. Complexify $\theta$ in a small fixed disc as well. Use inverse transport on every backward hop and define the sign by the same positive-band contour. Since $H-H_0$ and its weighted conjugate on the changed link have norm bounded by $C_{r_1}|\theta|$, contour invertibility persists, with the same exponential estimates and Taylor bounds. Transpose skew symmetry of $CD$ continues analytically from real $u,\theta$. Thus
$$
 F_N(\theta,u)=\frac{\operatorname{Pf}(CD(\theta,u))}
                       {p_\# N^{-12}\theta^4}
$$
has a removable singularity at $\theta=0$ and is uniformly bounded in a fixed smaller polydisc. Indeed the complex Schur bounds above give $|\det M|\le C N^{-24}|\theta|^8$, which bounds the Pfaffian modulus by squaring, and the first four Taylor coefficients below order four vanish. On the real interval $F_N(0,u)=u^4$ by (1) and the physical positive orientation; this extends holomorphically. Cauchy's estimate in $\theta$ therefore gives $|F_N(\theta,u)-u^4|\le C|\theta|$ on any smaller circle $|u|=r>0$. For every fixed real nonzero $\theta$, the numerator also vanishes to fourth order in $u$ at zero by the preceding argument. On $|u|\le r$, apply the maximum principle to $(F_N-u^4)/u^4$, with its removable singularity, to obtain $|F_N(\theta,u)-u^4|\le C|\theta||u|^4$. For real $r\le|u|\le1$, (1) gives the same result after increasing $C$ by a fixed factor. Thus
$$
 \left|\frac{p(g)}{p_\#}-N^{-12}|\theta|^4 n_3^4\right|
 \le C N^{-12}|\theta|^5 n_3^4 .
 \tag{3}
$$
This concerns the exact flat resonant exterior with one variable spatial link. The different radius of an independently perturbed exterior requires separate control.

I accept the one-link spectral assertions in [the conditional source theorem](resonant_sparse_links.md), Git blob __5eda3af42198b71da9a6d4f00d37ec2ee0fbc02e__. Equation (2) here gives the coefficient one in its resonant block; (1) here proves the uniform absolute error it uses.

Signed by OpenAI Codex, independent reviewer __source_review__.
