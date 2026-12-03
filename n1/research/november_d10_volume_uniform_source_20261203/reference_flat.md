# Period dependence of the scalar slope and its equal-slice contact on flat Wilson fields

On any commuting flat background the two coefficients needed for the reference-period subtraction reduce to the same four-dimensional Fourier average, with different weights. Write $m$ for the common real dimensionless bare mass, $|m|\le1/2592$, $x=1+m$, and $N_\nu=P_\nu/a$ for the integer periods. For a fixed adjoint color eigenline the grid comprises $p_\nu=(2\pi j_\nu+\theta_\nu)/N_\nu$, $0\le j_\nu<N_\nu$, where the temporal angle contains the original AP phase $\pi$. The flat holonomies can cancel that phase on charged lines. There are three color lines, one neutral and two with conjugate gauge phases. Let $Q_{N,\theta}$ denote the grid average and $I$ normalized integration on $[-\pi,\pi)^4$.

Define $w_\nu=1-\cos p_\nu$, $W_s=\sum_{i=1}^3 w_i$, $W=\sum_{\nu=0}^3 w_\nu$, and

$$
 d_m=(m+W)^2+\sum_\nu\sin^2p_\nu,\qquad
 s_m=\frac{m+W}{d_m},\qquad
 \omega_m=\frac{x W_s}{x+W_s}.
$$

At invertible flat configurations the local *additive* mass slope and the equal-slice hole excess per spatial site, respectively, are

$$
 b_{\rm flat}=2\sum_{\rm color}Q_{N,\theta}s_m,\qquad
 c_{\rm flat}=2\sum_{\rm color}Q_{N,\theta}(\omega_m s_m).             \tag{1}
$$

Here the logarithmic slope $r$ of the excess note is $xb_{\rm flat}$. The corresponding bulk readings are $b_\infty(m)=6 I s_m$ and $c_\infty(m)=6 I(\omega_m s_m)$, independent of the twists.

Indeed the original spin matrix has symbol $(m+W)I+i\sum_\nu\gamma_\nu\sin p_\nu$. Half its inverse spin trace is $2s_m$, giving (1) by differentiating the oriented Pfaffian. For $c_{\rm flat}$ the mass-variation direction on each time slice is the spatial matrix $\delta B=xI-x^2B^{-1}$ with $B=x+W_s$. Conjugating this variation by $B^{-1/2}$ gives $xB^{-1}-x^2B^{-2}$, exactly the hole insertion $Q_1-D_1^2$ in the excess evaluated on constant unit tags. Only the middle Fock multiplier is varied; the pairing shear is independent of the spatial scalar Wilson mass. Equivalently differentiate the original free Gaussian in this spatial convolution direction, holding $\delta B$ fixed. It adds the spin-scalar $\omega_m(p)$ to the precision at first order, hence the second formula. Unitary spatial translations and the thermal trace make the homogeneous derivative a single-slice reading times $N_t$. A fixed temporal holonomy is a unitary twist of that free trace. At identity holonomy this is the ordinary free AP trace. Equation (1) is a fixed-background or constant-flat-history calculation, not a full Haar expectation or a separate state positivity theorem at each holonomy. [Original hole excess, equations (1)–(4)](scalar_excess.md). [Homogeneous slice multiplier in the canonical normalization](../intrinsic_covariance_20261125/local_mass_sources.md).

## Uniform in all holonomy angles and rectangular periods

Let $N_*=\min_\nu N_\nu$. There is an absolute constant $C$, valid throughout $0<|m|\le1/2592$, such that

$$
 |b_{\rm flat}-b_\infty(m)|\le C N_*^{-6}|m|^{-3},\qquad
 |c_{\rm flat}-c_\infty(m)|\le C N_*^{-6}|m|^{-1}.                  \tag{2}
$$

For the *same* bare mass $|m|\ge\mu_0a$ with $\mu_0>0$ and all $P_\nu\ge P_*>0$, the right-hand sides are at most $C P_*^{-6}\mu_0^{-3}a^3$ and $C P_*^{-6}\mu_0^{-1}a^5$. Taking the difference between two physical tori doubles the constants even for different flat holonomies and aspect ratios. Multiplication by $x^{-2}$ preserves the contact estimate at common $m$. The two rates suffice for the $a^{-3}$ and $a^{-2}$ scalar reference subtractions on these backgrounds.

For the proof set $\rho=|m|+|p|$ in a sufficiently small fixed ball about $p=0$. There $d_m\asymp \rho^2$. For example, if $|p|\ge |m|/2$, the sine square sum alone controls $\rho^2$; otherwise $W\le C|p|^2$ and $|m+W|\ge|m|/2$ after choosing the ball sufficiently small. Away from the ball $d_m$ is bounded below uniformly, as simultaneous sine zeros away from zero have $W\in\{2,4,6,8\}$. For each differentiation order $j$ needed below the trigonometric symbol and the product rule give $|\partial^j d_m|\le C_j\rho^{2-j}$ in the ball and $|\partial^j(m+W)|\le C_j\rho^{1-j}$. Differentiating $d_m^{-1}d_m=1$ inductively gives $|\partial^j d_m^{-1}|\le C_j\rho^{-2-j}$. Since $x+W_s$ is uniformly positive and $W_s$ vanishes quadratically, $|\partial^j\omega_m|\le C_j\rho^{2-j}$. In these inequalities constants can be enlarged for $j>2$, when the negative power is only a majorant. Therefore

$$
 |\partial^j s_m|\le C_j\rho^{-1-j},\qquad
 |\partial^j(\omega_m s_m)|\le C_j\rho^{1-j}.                       \tag{3}
$$

The $L^1$ costs of six derivatives in any one coordinate are respectively $C|m|^{-3}$ and $C|m|^{-1}$, by integrating the bounds against $r^3\,dr$ in four dimensions. For a smooth periodic symbol $f$, integrate its Fourier coefficient by parts six times along a coordinate of maximal frequency. The twisted grid average selects the frequencies $(N_0\ell_0,\ldots,N_3\ell_3)$ with phase of modulus one. The nonzero modes sum to at most
$C N_*^{-6}(\sum_{\ell\ne0}|\ell|_\infty^{-6})\max_\nu\|\partial_\nu^6 f\|_1$.
The series converges in four dimensions and includes every winding. This proves (2) with no separation or volume factor.

## The untwisted gauge field and the exactly massless limit

On a cubic grid with identity gauge holonomies, the temporal AP phase keeps every momentum at distance at least $\pi/N$ from the origin. Uniformly in **all** $|m|\le1/2592$, including $m=0$, one obtains

$$
 |b_{\rm flat}-b_\infty(m)|\le C N^{-3},\qquad
 |c_{\rm flat}-c_\infty(m)|\le C N^{-5}.                             \tag{4}
$$

Use a smooth cutoff around $|p|\le2/N$, annuli of radii $R=2^j/N$ out to a fixed radius, and a smooth remaining part. On the lowest ball the integral and grid bounds cost $C N^{-3}$ and $C N^{-5}$. This follows from (3) with $j=0$ and the AP gap for the slope; for the contact use the sharper bound $|\omega_m s_m|\le C |p|^2/(|m|+|p|)\le C|p|$. Only $O(1)$ grid nodes lie in that ball. On each annulus (3) bounds derivatives of the slope by $C_j R^{-1-j}$. For the contact use derivatives of $\omega_m$ bounded by $C_j R^{2-j}$ there and those of $s_m$ by $C_j R^{-1-j}$, yielding $C_j R^{1-j}$. A smooth radial partition has derivative costs $C_jR^{-j}$. The six-derivative Fourier estimate on each cut-off annulus therefore costs $C N^{-6}R^{3-6}$ and $C N^{-6}R^{5-6}$, respectively. Both dyadic sums are dominated by the smallest radius. The smooth remainder costs $O(N^{-6})$.

At $m=0$ the Wilson identity $\sin^2p_\nu=2w_\nu-w_\nu^2$ gives exactly

$$
 s_0-\tfrac12=-\frac{\sum_{\mu<\nu}w_\mu w_\nu}{d_0}.               \tag{5}
$$

The numerator vanishes to order four. Off zero, derivatives of this remainder satisfy $C_j |p|^{2-j}$, and multiplication by $\omega_0$ improves the bound to $C_j |p|^{4-j}$. The subtracted constant and $\omega_0/2$ are smooth, the latter with derivatives bounded at every order. The same dyadic argument with ten derivatives improves the errors in (4) at $m=0$ to $C N^{-6}$ and $C N^{-8}$. The momentum-zero value of the integrand has measure zero. On the original trivial-link AP grid it is never sampled. At exactly zero mass the remainder in (5) extends continuously by zero there. Thus the massless error estimates also hold uniformly over arbitrary twists on a cubic grid with this filled value: the lowest-ball remainder costs $O(N^{-6})$ and $O(N^{-8})$ even if a node is arbitrarily near or equal to zero. At an exactly singular flat field the normalized fixed-field coefficient is undefined; the resulting relative inequality for the undivided cofactor extends by continuity in the toron angles.

## Why a mass floor or a twist restriction matters for the slope

Consider spatial identity links and a flat fundamental temporal seam holonomy $\operatorname{diag}(i,-i)$. It cancels AP on the two charged adjoint lines. At positive mass each has one exact zero-momentum value $s_m(0)=1/m$. On the cubic torus every *other* momentum lies at distance at least $\pi/N$. Apply the proof of (4) with these two zero-momentum nodes omitted from the discrete sum, keeping the full integral. It gives

$$
 b_{\rm flat}(N,m)-b_\infty(m)=\frac{4}{N^4m}+O(N^{-3})              \tag{6}
$$

with uniform remainder for $0<m\le1/2592$. Thus the difference between the same flat seam on the $N$ and $2N$ tori at common bare mass is $4(1-2^{-4})/(N^4 m)+O(N^{-3})$. With $a=P/N$ at fixed $P$ and dimensionless $m=1/N^2$ this is of order $N^{-2}$, which is larger than the $O(a^3)$ slope-subtraction budget. This counterexample concerns a class of individual legitimate flat gauge histories. The full signed gauge integral includes the Pfaffian, which suppresses the zero modes as $m\downarrow0$. Its reference-period price requires a separate same-history estimate.

## Leading winding coefficient at a nonzero physical mass

For fixed physical lengths $P_\nu$, fixed twists, and $m(a)/a\to\mu\ne0$, write $X_\ell=(P_\nu\ell_\nu)_\nu$. Define the continuum massive scalar Green function off the origin by

$$
 G_\mu(X)=\int_0^\infty (4\pi t)^{-2}
           \exp[-\mu^2t-|X|^2/(4t)]\,dt,\qquad X\ne0 .
$$

The reference-period errors have explicit leading coefficients:

$$
 \begin{aligned}
 \lim_{a\to0}\frac{b_{\rm flat}-b_\infty(m(a))}{a^3}
   &=2\mu\sum_{\rm color}\sum_{\ell\ne0}
          e^{i\ell\cdot\theta}\,G_\mu(X_\ell),\\
 \lim_{a\to0}\frac{c_{\rm flat}-c_\infty(m(a))}{a^5}
   &=-\mu\sum_{\rm color}\sum_{\ell\ne0}
          e^{i\ell\cdot\theta}\,\Delta_{\rm spatial}G_\mu(X_\ell).
 \end{aligned}                                                       \tag{7}
$$

The paired winding terms are real. The infinite-volume symbols on the left are evaluated at the actual bare $m(a)$ at that cutoff.

For each winding the integration variable $p=ak$ ranges over an expanding Brillouin box. After taking out the appropriate power of $a$, the two rescaled integrands are $a s_{m(a)}(ak)$ and $a^{-1}\omega_{m(a)}(ak)s_{m(a)}(ak)$. On compact $k$ sets they converge with six derivatives to $\mu/(|k|^2+\mu^2)$ and $\mu |k_{\rm spatial}|^2/[2(|k|^2+\mu^2)]$. This follows by differentiating the trigonometric formulas at fixed $k$, with $m(a)/a\to\mu$ keeping the limiting denominator positive. Choose a coordinate $\nu$ of maximum $|X_{\ell,\nu}|$ and integrate by parts six times. Periodicity cancels the boundary terms, since $P_\nu/a$ is an integer. The sixth derivatives in the rescaled box are bounded by $C(1+|k|)^{-7}$ and $C(1+|k|)^{-5}$ respectively by (3) near the origin in lattice variables and smooth bounds elsewhere. Both are integrable in four dimensions. Extending those differentiated integrands by zero outside the box, dominated convergence gives the Fourier transforms of the corresponding sixth derivatives. The cost of the six integrations is bounded by $C(P_*|\ell|_\infty)^{-6}$, summable over all nonzero windings and independent of $a$. This justifies termwise limits of the Fourier series. The Fourier transform of $(|k|^2+\mu^2)^{-1}$ away from zero is the displayed heat integral, by the Laplace transform and the Fourier transform of the Gaussian (equivalently in tempered distributions). Multiplication by $|k_{\rm spatial}|^2$ gives $-\Delta_{\rm spatial}$. This proves (7), including the physical sign for negative $\mu$.


[The exact fixture](verify_reference_flat.py) compares the temporal Wilson grid determinant against a two-mode paired Fock trace with four holonomy phases. It verifies the first derivative, the hole excess and the exactly singular periodic exception in 140 invertible cases, plus the identity (5) and the zero-mode coefficient in (6). The winding limits and the interacting lift use the analytic proofs above.

[The signed high-stiffness corollary on a common calendar](reference_massless.md) applies these bounds to the original integrated coefficients.
