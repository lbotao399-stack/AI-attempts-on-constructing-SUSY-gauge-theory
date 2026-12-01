# The time component of the original two-ghost variation

**Independent review by OpenAI Codex.** On the compact Wilson–Majorana lattice, retain the [original variation (15), the curvature (4) and its four leaves](../stage30_20261124/wilson/ward/current_and_ward.md). The spinor profiles take constant values on the support of the spatial polynomial being varied. The time-channel component means contraction of its two symmetric spinor indices with $\gamma_0 C^{-1}/4$. The temporal profile can obey its original seam condition.

## Projection on a spatial gauge polynomial

For a positive spatial link $U=U_{x,i}$ with endpoint $y=x+e_i$, put $a_{x,i}(\xi)=\lambda_x^{jT}C\gamma_i\xi T_j$. The odd link variation is
$$
 Q_\xi U=\tfrac g2(a_{x,i}(\xi)U+U a_{y,i}(\xi)).
$$
In the anticommutator, crossed endpoint terms cancel by the graded product rule. The remaining two-gluino terms are $g^2/4$ times
$$
 -\{a_{x,i}(\xi),a_{x,i}(\zeta)\}U
       +U\{a_{y,i}(\xi),a_{y,i}(\zeta)\}.
$$
Since $C\gamma_i$ and $\gamma_0 C^{-1}$ are symmetric and $\gamma_i\gamma_0\gamma_i=-\gamma_0$ for spatial $i$, the projected anticommutator at one site equals $-\tfrac14\lambda^{jT}C\gamma_0\lambda^k[T_j,T_k]$ (canonical color contraction). Here $\lambda^{jT}C\gamma_0\lambda^k$ is antisymmetric in its two adjoint colors. The site expression is independent of $i$, so the two-gluino contribution is a single site gauge transformation on all spatial links, annihilating any gauge-invariant spatial function.

For the curvature terms, $\gamma(F)^TC=-C\gamma(F)$ gives $Q_\xi a_i(\zeta)=g^{-1}\xi^TC\gamma(F^j)\gamma_i\zeta\,T_j$. Its symmetric time projection is $2F_{0i}/g$ by the Clifford trace $\operatorname{tr}(\gamma_0\gamma(F)\gamma_i)/4=F_{0i}$. Consequently the surviving link tangent is
$$
 F_{0i}(x)U+U F_{0i}(y).
$$
For a gauge-invariant scalar multiplication $f$, the projected scalar variation is therefore $\sum_{x,i,j} F_{0i}^j(x)D_{x,i}^j f$, where $D_{x,i}^j=L_{(x,i)}^j+R_{(x-e_i,i)}^j$ differentiates its outgoing and incoming spatial links in their common site frame. Both derivatives have the same sign. The indices in the sum label sites, spatial lattice axes and adjoint color axes, respectively.

## Original four-leaf transfer insertion

For the links $W,U,V'$ on three successive time slices, the four color quaternions entering $F_{0i}(x)$ are those of $V'_e U_e^{-1}$, $U_e W_e^{-1}$, $W_b^{-1}U_b$, and $U_b^{-1}V'_b$ in temporal gauge, with $e=(x,i)$, $b=(x-e_i,i)$. Their imaginary parts enter with coefficient $1/2$. The derivative of its positive Wilson slab kernel gives $\beta q^j/2$ in the matching frames. Thus the [full clover insertion (1)](../wilson_temporal_clover_sources/README.md) with original middle coefficient $D_{x,i}^j f$ and no gluino rows is exactly
$$
 W_f=\beta^{-1}K^{1/2}\sum_D\{D,B M_{Df}\}K^{1/2}.
$$
Here $M_h$ denotes multiplication by $h$, $B=vF_{\rm can}$, $K$ is the temporal kinetic convolution, and the sum runs over the displayed site, axis and color derivatives. The two terms act on opposite sides of the *same* marked middle time. In the kinetic-centered convention each of the $M$ time steps of the ordinary thermal path integral is represented by $T=K^{1/2}BK^{1/2}$, with this stated step replaced by $W_f$ and with the final Gauss projection. Other nonoverlapping physical insertions keep their original time order. This retains the holonomy integration and the ordinary fermion trace at either bare mass sign.

Let $\mathcal L=\sum_D D^2$, $G=B^{1/2}K^{1/2}$, and $\tau=\|G^\dagger G\|_{\rm phys}$. On the smooth core $[\mathcal L,M_f]=\sum_D\{D,M_{Df}\}$. Commuting the scalar $M_{Df}$ with $B$ gives $\sum_D\{D,BM_{Df}\}=\{B,[\mathcal L,M_f]\}/2$. The unsymmetrized term $D(B)$ is included by this equality. Thus
$$
 W_f=G^\dagger Y_fG,\qquad
 Y_f=[J,M_f],\qquad
 J=\frac{B^{1/2}\mathcal L B^{-1/2}
             +B^{-1/2}\mathcal L B^{1/2}}{2\beta}.
$$
For real $f$, $J$ is symmetric and $Y_f$ skew on the smooth gauge-invariant domain at finite volume. These identities are differential expressions on that domain and marked-transfer identities after dressing; selfadjointness of a chosen extension of $J$ is unnecessary. With $V=GG^\dagger/\tau$ and $G/\sqrt\tau=V^{1/2}U$ its physical polar decomposition, conjugation by $U$ takes $W_f/\tau$ to $V^{1/2}Y_f V^{1/2}$. No inverse kinetic multiplier is applied to an unrestricted state.

In particular the *canonical* commutator on the time-zero algebra is exactly the bounded multiplication
$$
 [Y_f,M_f]=\frac2\beta\sum_D M_{(Df)^2}.
$$
This follows from $[[D^2,M_f],M_f]=2M_{(Df)^2}$ and $[M_f,B]=0$. It tests the reduced transfer representative with two canonical matrix elements. It is not an identification of the commutator with a raw coincident Grassmann or doubled-clover path product.

## A quantitative test against the physical logarithmic time generator

Take $f_l=\cos(l\theta)$ for one elementary spatial square of class angle $\theta$. At each of its four vertices exactly two spatial axes enter, and each such $D$ acts on just one square edge. For any one edge, left or right rotation by $T_j=-i\sigma_j/2$ gives summed squared angular gradient $l^2\sin^2(l\theta)/4$. This is obtained along the Cartan axis and then rotated to any frame by the adjoint action, with the central group elements covered by continuity. Hence
$$
 \sum_D(Df_l)^2=2l^2\sin^2(l\theta),\qquad
 [Y_{f_l},M_{f_l}]=4l^2 M_{\sin^2(l\theta)}/\beta .
$$
This operator identity can be tested in the normalized *full* positive physical thermal trace for every integer period $M\ge3$. In fact $\langle\sin^2(l\theta)\rangle_M\to1/2$ uniformly for $l/\beta\to\infty$. To obtain the required cosine estimate at finite $M$, the joint-label argument of the [square excitation proof](square_review.md) uses $\|G_0P_j\|_{2M}^2=\|P_jG_0^\dagger G_0P_j\|_M\le e^{C\beta}\|P_jTP_j\|_M$ and Schatten Hölder on the two sides of each bounded angular block. The same factorial sum bounds $\|G^\dagger f_{2l}G\|_M/\|T\|_M$; the remaining $M-1$ unmarked transfers have the conjugate Schatten norm. The ground limit is also valid for each normalized finite-volume physical ground vector $\Omega$ in the slice-centered convention.

For the actual selfadjoint $H=-a_t^{-1}\log V$, one has on this ground vector
$$
 \langle [[-a_t H,M_{f_l}],M_{f_l}]\rangle_\Omega
 =2a_t\langle f_l\Omega,H f_l\Omega\rangle .
$$
Put $s_l=l\log(l/\beta)$. The sharp one-square energy concentration and its inverse half-step moment give $a_t\langle f_l\Omega,H f_l\Omega\rangle/s_l\to2$, since $\|f_l\Omega\|^2\to1/2$ and the normalized energy tends to $4s_l$ in relative mean square. Therefore
$$
 \frac{\beta\log(l/\beta)}{l}
 \frac{\langle [Y_{f_l},M_{f_l}]\rangle_\Omega}
      {\big|\langle [[a_t H,M_{f_l}],M_{f_l}]\rangle_\Omega\big|}
 \longrightarrow \tfrac12 .
$$
Both vectors $\Omega,f_l\Omega$ are smooth at finite spatial volume: the ground-state equation applies the smooth compact Wilson kernel with smooth, strictly positive Fock factors. The inverse half-step moment established for $f_l$ also puts $f_l\Omega$ in $\operatorname{ran} V^{1/2}=\operatorname{ran}G$, as is $\Omega$. Thus equality of the dressed transfer insertions would imply equality of the two tested forms on these precise vectors. No unproved common domain on the entire physical Hilbert space is required. The ground expectation of the explicit bounded left multiplication and the spectral mean on the right pass to the fixed-spacing spatial limits by the same square estimates. The ratio diverges without the prefactor at every fixed $\beta$, excluding any fixed scalar multiple of Hamiltonian translation on all original time-zero Wilson polynomials.

## Central time difference at the transfer level

There is a separate test of the centered displacement of the *entire* observable by one unmarked time step on either side. Use two outside boundary slices. The projected variation has mark $VY_f V$, whereas the central shift $[f(t+1)-f(t-1)]/2$ has, up to the chosen sign for Euclidean ordering, the two-step matrix $(V^2M_f-M_f V^2)/2$. These differ in where the same original scalar function is evaluated. If the two matrices agreed up to a nonzero constant, reduction on the dense spectral subspaces of $V$ would identify $Y_f$ with the corresponding form $(V M_f V^{-1}-V^{-1}M_f V)/2$. Its antisymmetric ground-state double-commutator test has absolute value
$$
 \langle f_l\Omega,(V^{-1}-V) f_l\Omega\rangle .
$$
To justify the inverse, test the two-step equality with $\Omega$ and $V^{-1}\mathbf1_{[r,1]}(V) f_l\Omega$ and then take $r\downarrow0$. The inverse quadratic form converges by the inverse half-step bound and the other factors are bounded on these test vectors. Equivalently the expression is the integral of $e^{a_tE}-e^{-a_tE}$ against the spectral measure of $f_l\Omega$. By the sharp energy window and the upper exponential moment, the logarithm of this positive test divided by $s_l$ tends to four. The clover test above grows as $2l^2/\beta$ at fixed coupling. Thus the two-time displacement cannot coincide with the projected mark for all spatial Wilson polynomials either. These tests concern the exact finite-spacing bare algebra; they do not address renormalized low-energy closure or conservation of a continuum supercharge.

The principal differential expression has an exact electric spectrum before multiplication by the spatial density. At one site-axis pair with outgoing and incoming link spins $j_e,j_b$, the difference $L_e-R_b$ generates their ordinary local gauge rotation. Coupling those two endpoint factors to spin $q$ gives
$$
 -\sum_a (L_e^a+R_b^a)^2
   =2[j_e(j_e+1)+j_b(j_b+1)]-q(q+1)
   \ge (j_e-j_b)^2+j_e+j_b .
$$
This is the identity $(L+R)^2=2(L^2+R^2)-(L-R)^2$ and $q\le j_e+j_b$. Distinct site-axis pairs use distinct endpoint Peter–Weyl factors, including when their two ends lie on the same physical link, since left and right actions commute. In particular on the single-square character $\chi_{l/2}(U_\square)$ each of eight nontrivial pairs couples spin $l/2$ to zero. Hence $-\mathcal L$ acts there by $2l(l+2)$, consistently with the quadratic high-harmonic scale of the commutator test.
