# Axial Ward root displacement from coordinate differences of the scalar Wilson inverse

Use the separated original [singlet axial Ward ratio](signed_singlet_axial_ward_zero.md). In the free lattice take its displacement $x$ to have respectively one, two or three components equal to a positive integer $R$ and the others zero. For these three directions the free root displacements have leading values $-72/R^4$, $-306/R^6$, and $+8/(3R^4)$. The signed comparison on the common slow shrinking-radius window transfers these coefficients to the corresponding original Ward roots.

**Exact lattice difference identity.** In Fourier variables set $\widehat p_i=2\sin(p_i/2)$ and at zero bare mass denote by $H$ the inverse Fourier transform of $[W^2+\sum_i\sin^2p_i]^{-1}$, with $W=\sum_i\widehat p_i^2/2$ in the four Euclidean axes. Write $W H$ for the position kernel with the Wilson multiplier inserted. The exact denominator is $2W+\tfrac12\sum_{i<j}\widehat p_i^2\widehat p_j^2$. Thus for $x\ne0$, using $\delta_i^2 f=f(x+e_i)+f(x-e_i)-2f(x)$,

$$
 WH(x)=-\frac14\sum_{i<j\;\mathrm{coordinate\ planes}}\delta_i^2\delta_j^2 H(x).
$$

The scalar part of the propagator $S$ is $WH$, and its vector coefficient in direction $i$ is $-\nabla_i^c H$, where $\nabla_i^cf=[f(x+e_i)-f(x-e_i)]/2$. For the inserted propagator $W S$ the respective entries are $W^2H$ and $-\nabla_i^c (WH)$. At bare mass zero the measured ratio is $\operatorname{Re}\operatorname{tr}(S^* W S)/\operatorname{tr}(S^*S)$. Along each coordinate diagonal all occupied-axis vector coefficients are equal and all others vanish, by permutation and reflection symmetry.

The first two terms of $H$ away from the origin are

$$
 H_0(x)=\frac{1}{4\pi^2 |x|^2},\qquad
 H_2(x)=\frac13\sum_{i\;\mathrm{coordinate\ axes}}
         \partial_i^4\left[-\frac{\log|x|}{8\pi^2}\right].
$$

Indeed the quadratic denominator correction is $|p|^4/4-\sum_i p_i^4/3$ beyond $|p|^2$. The constant term $-1/4$ in its inverse expansion contributes only a contact. The kernel of $|p|^{-4}$ is $-\log|x|/(8\pi^2)$ modulo a constant. A smooth small-momentum cutoff changes these separated homogeneous expansions by arbitrarily decaying terms. On any dyadic shell near zero the remaining inverse-symbol derivatives of order $k$ cost $C_k |p|^{2-k}$. Integrating by parts off the low ball of radius $|x|^{-1}$ and summing shells bounds every fixed $j$th lattice difference of the remainder by $C_j |x|^{-6-j}$.

The degree $-6$ and $-8$ contributions to $WH$ are consequently

$$
 \begin{aligned}
 w_6&=-\tfrac14\sum_{i<j\;\mathrm{coordinate\ planes}}\partial_i^2\partial_j^2H_0,\\
 w_8&=-\tfrac14\sum_{i<j\;\mathrm{coordinate\ planes}}
 \left[\partial_i^2\partial_j^2H_2+
 (\partial_i^4\partial_j^2+\partial_i^2\partial_j^4)H_0/12\right].
 \end{aligned}
$$

At each unit displacement below the entries are ordinary derivatives multiplied by $\pi^2$; label $1$ denotes the first occupied axis.

| Displacement | $\partial_1 H_0$ | $\partial_1 w_6$ | $\partial_1 w_8$ | $\partial_1^3 w_6/6$ |
|---|---:|---:|---:|---:|
| $(1,0,0,0)$ | $-1/2$ | $-36$ | $-2328$ | $-336$ |
| $(1,1,0,0)$ | $-1/8$ | $0$ | $-141/4$ | $-3$ |
| $(1,1,1,0)$ | $-1/18$ | $4/27$ | $-1544/729$ | $-208/729$ |

For example on the axis, harmonicity gives $w_6=\sum_i\partial_i^4H_0/8=6/(\pi^2 R^6)$ there. On the two-component diagonal the leading vector difference vanishes. Expanding $\nabla_1^c=\partial_1+\partial_1^3/6+\cdots$ makes the next vector ratio coefficient $(-141/4-3)/(-1/8)=306$. In all cases $WH=O(R^{-6})$, $W^2H=O(R^{-8})$ and the nonzero $S$ vector component has size bounded below by $c R^{-3}$. Hence scalar products do not affect these first coefficients, also in the cancellation direction. The ratios at bare zero are respectively

$$
 72 R^{-4}+O(R^{-6}),\qquad
 306 R^{-6}+O(R^{-8}),\qquad
 -\tfrac83R^{-4}+O(R^{-6}).
$$

**Roots.** Uniformly for $|m|R\le1$, the separated free $S$ has norm bounded below by $cR^{-3}$ by the big-distance Bessel kernel in the source theorem. Differentiation in $m$ inserts $-D_W^{-2}$, whose small-shell norm and order-$k$ derivatives cost $C_k |p|^{-2-k}$. A Wilson insertion adds two powers of momentum. The dyadic bounds thus give $S=O(R^{-3})$, $\partial_m S=O(R^{-2})$, $W S=O(R^{-5})$, and $\partial_m(WS)=O(R^{-4})$. It follows by the quotient rule that the mass derivative of the free ratio is $1+O(1/R)$. The ratio has a unique root on $|m|R\le1$ for large $R$, with the negative of the displayed leading coefficient. For the actual signed values, choose the fixed-radius convergence threshold in the source proof for all three placements with uniform error $e^{-j}$ through radius $j$. The normalized ratios then differ from the free ones by $o(R^{-M})$ for each fixed positive $M$ throughout $R\le L_N$, since the denominator is bounded below in magnitude by $c R^{-6}$. Bracketing the true values on either side of the free zero therefore gives the same leading displacements for roots in this interval. This uses continuity on the finite signed theory; uniqueness there would require a separate derivative comparison.

**Independent lattice quadrature.** For transverse momentum $p_\perp$ relative to the first occupied axis, put $b=1+m+W_\perp$ and $E=2\operatorname{arsinh}\sqrt{[(b-1)^2+\sum_{i\perp1}\sin^2p_i]/(4b)}$. The exact axial Fourier-integrated scalar denominator is $e^{-RE}/(2b\sinh E)$. The first vector numerator multiplies it by $\sinh E$, the scalar numerator by $b-\cosh E$, and the Wilson-inserted coefficients by the additional pole value $b-m-\cosh E$. Reflection multiplies these remaining octant integrands by one transverse cosine $\cos(Rp_i)$ for each other occupied axis. The [standalone replay](verify_axial_displacement.py) uses the full transverse Brillouin octant, segmented Gauss–Legendre quadrature and an algebraically cancellation-free expression for the Wilson pole numerator. Its exact rational Taylor-jet calculation independently checks the three leading coefficients. The scaled numerical ratios give

| $R$ | Axis, $R^4$ | Two axes, $R^6$ | Three axes, $R^4$ |
|---:|---:|---:|---:|
| 32 | 76.83351965 | 301.64835874 | -2.62700905 |
| 64 | 73.14450241 | 304.76845715 | -2.65680826 |
| 128 | 72.28245009 | 305.68257476 | -2.66420588 |
| 256 | 72.07038722 | 305.92003723 | -2.66605171 |

The maximum absolute differences between quadrature orders 11 and 14 across these four radii were $3.60\times10^{-12}$, $1.44\times10^{-8}$ and $1.18\times10^{-12}$ in the respective scaled columns. These are observed convergence checks. The sign brackets are evaluated directly at nonzero masses.
