# Matching the bare Wilson stiffness at the heavy Majorana crossover

At a fixed physical period of the submitted $SU(2)$ family let $s$ denote the number of fine sites per direction, $V=s^4$ and $\beta$ its bare coefficient of the sum $E$ of the normalized fundamental plaquette defects. Write $y_P=1-\operatorname{tr}_{\mathbf2}U_P/2$ at face $P$. Add the original positive-mass adjoint Wilson–Majorana Pfaffian $P_m$ with antiperiodic time seam, put $h=(4+m)^{-1}$, and use **bare Wilson stiffness $\beta-4h^4$** in this modified finite theory. If
$$
 m\longrightarrow\infty,\qquad Vh^4/\beta^2\longrightarrow t<\infty ,
$$
the modified normalized gauge measure converges to the submitted pure Wilson gauge measure in total variation. For every fixed finite $p\ge1$ their likelihood ratio converges to one in $L^p$ of the pure measure. For the unnormalized partitions and the Pfaffian at flat links with the same spin seam,
$$
 \frac{Z_{\rm Maj}(\beta-4h^4,m)}{P_m(I) Z_{\rm pure}(\beta)}
       \longrightarrow \exp(45t/4).
$$
With the additional bare stiffness shift $+5h^4/(2\beta)$, this ratio instead tends to one. Both conclusions extend to arbitrary common normalized gauge transitions, including the entire submitted Wilson history at this physical period.

**The two plaquette terms.** The [uniform four-hop expansion](compact_stiffness_comparison.md) with $q=4h$ gives a logarithmic error bounded by $2Vq^6/(1-q)$. This tends to zero since $Vh^4=O(\beta^2)$ and the [actual bare stiffness](selected_lattice_curvature.md) grows logarithmically in $s$. For an $SU(2)$ quaternion $U_P$, its squared imaginary part equals $2y_P-y_P^2$. The change of stiffness therefore gives the following log density relative to $P_m(I)e^{-\beta E}$:
$$
 4h^4 E+\log[P_m(U)/P_m(I)]
       =2h^4\sum_{P\,\mathrm{plaquettes}}y_P^2+O(Vq^6).
 \tag{1}
$$
In the pure law $\beta y_P$ has the limiting distribution of one quarter of a chi-squared variable with three real degrees of freedom. Indeed the imaginary quaternion vector multiplied by $\sqrt\beta$ has covariance $I_3/2$ in the [microscopic Maxwell limit](selected_lattice_curvature.md); the real part tends to one and $y_P$ is the squared imaginary part divided by one plus the real part away from $U_P=-I$. Its first and second limiting moments are $3/4$ and $15/16$. To pass to moments of any fixed degree, the [electric convolution estimate](../wilson/signed_window/temporal_plaquette_transfer.md) gives $\mathbb E e^{\beta y_P/2}\le2^{3/2}$ on each plaquette, using the chosen plane as temporal in the pure law.

These moments also hold for the spatially averaged powers in $L^1$. In each plane orientation, clip the test $(\beta y_P)^j$ at a fixed number for $j=1,2$. The $L^1$ error is uniformly small as the clipping number grows by the preceding exponential bound. The $L^1$ deviation of the entire lattice average from the limiting clipped mean is at most the mean absolute deviation of a fixed finite cube average, by translation invariance and convexity. The fixed-cube limit is given by the Maxwell joint law. Convolutions between two fixed translates of the limiting Gaussian variables tend to zero in covariance as their separation grows, by the bounded momentum projection and Fourier decay. Thus the variance of the clipped Maxwell cube average tends to zero as the cube side grows. Removing the clip gives
$$
 \frac{\beta E}{V}\longrightarrow\frac92,\qquad
 \frac{\beta^2}{V}\sum_{P\,\mathrm{plaquettes}}y_P^2
           \longrightarrow\frac{45}{8}
 \quad\text{in }L^1 .
 \tag{2}
$$
The factors of six count the six unoriented coordinate planes.

**Uniform exponential moments of the positive remainder.** Fix $p>0$. For sufficiently large $s$, all $0\le y\le2$ satisfy
$$
 e^{12p h^4y^2}\le1+C_p h^4\beta^{-2}e^{\beta y/2}.
$$
Indeed $e^z-1\le z e^z$, $12p h^4y^2$ is bounded and $(\beta y)^2 e^{-\beta y/2}$ is bounded. For a single plane orientation every plaquette in that group can be designated temporal. On any subset of $j$ distinct such plaquettes the same electric convolution estimate bounds the expectation of the product of $e^{\beta y_P/2}$ by $2^{3j/2}$, irrespective of their separations and time slabs. This follows by inserting the commuting positive relative convolutions on each slab, multiplying their norms and applying Schatten Hölder around the thermal trace. It also holds in the pure transfer with its scalar spatial factor and the original gauge projection. Expand the product of the last scalar inequalities over subsets of the $V$ plaquettes in this orientation. Its expectation is at most $(1+2^{3/2} C_p h^4/\beta^2)^V$. Scalar Hölder with six equal exponents under the positive pure gauge probability now gives
$$
 \mathbb E_{\beta}\exp\!\left(2p h^4\sum_{P\,\mathrm{plaquettes}}y_P^2\right)
        \le \exp(C'_p Vh^4/\beta^2).
 \tag{3}
$$
The constants may depend on the chosen moment but are independent of $s$. Equations (1)–(2) give convergence in probability of the log density to $45t/4$; (3) at a larger fixed exponent gives convergence of its exponential in every finite $L^p$. The extra positive stiffness change subtracts $5h^4 E/(2\beta)$ from (1). Its limit is $45t/4$ by (2) and its sign only decreases the exponential in (3). Normalizing by the true partition proves the claims.

On a common Markov history the full likelihood is its function of the fine field, so it has exactly the same moments. Conditional expectations give the likelihood at each remaining depth, and the maximal martingale inequality at an exponent greater than one controls their maximum deviation in probability. At $t>0$ the bare mass is of order $s/\sqrt{\beta}$; the [unshifted comparison](compact_stiffness_comparison.md) had $Vh^4/\beta$ bounded. This transfers every bounded gauge-history test and also tests bounded in a fixed dual $L^p$ norm. The separate [all-registered-insertion construction](heavy_gluino_recovery.md) handles the cutoff-dependent norms of the complete submitted bosonic hierarchy by an explicit faster mass choice.
