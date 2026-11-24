# Unsmeared electric and magnetic Wilson sources on an incident slice and slab

Use the original thermal Wilson–Majorana partition at $\beta=4\log N/K$, $K>0$, and any real $m_N\to0$. In one spatial slice let $f$ be any bounded continuous, simultaneous-color-invariant real test of a fixed finite family of spatial plaquette vectors $\sqrt\beta\,v$, transported along fixed spatial paths within that slice. Mark a fixed [electric color rotation](signed_electric_color_rotation.md) in an incident slab, at any fixed spatial offset. Its test vectors $\theta_e$ refer to the outgoing bonds of one vertex. Use the simultaneous color average and the half sum of the rotations and their inverses, denoting that positive gauge kernel ratio by $h_\beta$. If $G$ is the three-color lattice Maxwell curl with covariance $\Pi$, the original signed expectation satisfies
$$
 \lim_{N\to\infty}\langle f\,h_\beta\rangle_{m_N}
 =\mathbb E\left[
 f(G_{\rm spatial})\int_{SU(2)}
 e^{-\sum_e|\theta_e|^2/2}
 \cosh\!\left(\sum_e (\operatorname{Ad}_h\theta_e)\cdot G_e\right)\,dh
 \right].                                                        \tag{1}
$$
Here $dh$ is probability Haar measure and the sums run over the marked temporal faces with the orientations of the cited rotation formula. The spatial and temporal faces in (1) have their **actual common offsets**. No spatial averaging or large-separation limit is taken. The spatial test is independently root invariant; this statement does not test a relative color frame between the two roots. It applies at either endpoint. The spatial covariance in the two configurations with endpoints reversed is related by time reflection and simultaneous reversal of all temporal orientations, under which the hyperbolic cosine is unchanged.

## A bounded relative kernel for a mixed insertion

First assume $f$ bounded by one and Lipschitz. Let $S$ consist of the finitely many spatial bonds of its plaquettes and paths at the selected endpoint, identified also with the electric convolution bonds of the incident slab. As a function of the unscaled links, the spatial multiplication $O$ defined by $f$ has Lipschitz constant at most $C_f\sqrt\beta$ for the sum of bi-invariant link distances. Central convolution independently on each link of $S$ by the probability density
$$
  j_L(t)=
  \frac{(1+\cos t)^3[\sin(Lt)/\sin t]^6}
       {\int_{SU(2)}(1+\cos t)^3[\sin(Lt)/\sin t]^6\,dh}
$$
produces a real gauge-invariant multiplication $O_L$ with norm at most one. The class angle is $0\le t\le\pi$. Its density uses continuous endpoint values. With the Haar radial weight proportional to $\sin^2t\,dt$ the denominator is at least $cL^3$ by $0<t<(2L)^{-1}$. The corresponding unnormalized first moment is at most $CL^2$: on $t<1/L$ bound the character by $L$, on $1/L<t<\pi/2$ by $C/t$, and near $\pi$ the factor $(1+\cos t)^3$ cancels the denominator $\sin^6t$. Thus $\|O_L-O\|\le C_f\sqrt\beta/L$. On each link it contains only representations of dimension at most $6L+4$ since its convolution kernel is a polynomial of degree at most $6(L-1)+3$ in the fundamental character. Fix $A\ge1$ and take $L=\lceil A\sqrt\beta\rceil$. Clebsch–Gordan then bounds the change of each electric representation dimension under $O_L$ by $6L+4$.

Write $K$ for the original electric convolution and $K_\alpha$ for the same product with stiffness reduced to $\alpha\beta$ on $S$, $0<\alpha<1$. Let $D$ be the root-averaged Hermitian translation contraction producing $h_\beta$. It commutes with $K,K_\alpha$ and with the individual link dimension projections. The local Hermitian coordinate operator
$$
 H=\tfrac12(O_L D K_\alpha+K_\alpha D O_L)
$$
has bounded relative operator $K^{-1/2}HK^{-1/2}$, uniformly in $\beta$ at fixed $S,A,\alpha$. All statements here about inverses concern the bounded extensions from finite Fourier sums. To prove this it suffices to bound $K^{-1/2}O_L K_\alpha^{1/2}$ on these local links, since $\|K_\alpha^{1/2}K^{-1/2}\|\le\alpha^{-3|S|/4}$ by the one-link estimate.

In one link use $\lambda_d(x)=2e^{-x}I_d(x)/x$ and the [Bessel bounds (5)](physical_running_pressure.md). For integer $k\le C_A\sqrt\beta$ and $d'\le d+k$, the ratios $I_{j+1}/I_j\ge e^{-\operatorname{arsinh}((j+3/2)/\beta)}$ imply
$$
 \log\frac{\lambda_d(\alpha\beta)}{\lambda_{d'}(\beta)}
 \le \tfrac52\log(1/\alpha)
 -(1-\alpha)\beta\big(\sqrt{1+(d/\beta)^2}-1\big)
 +k(d+k+2)/\beta .
$$
For $d\le\beta$ the negative quadratic term absorbs $k d/\beta$ with constant remainder. For $d\ge\beta$ it bounds $-(1-\alpha)(\sqrt2-1)d$, which absorbs $kd/\beta$ for large $\beta$. The ratios are uniformly bounded at fixed $A,\alpha$. Partition dimensions into intervals of width $6L+4$ independently on each marked link. Each input block under $O_L$ meets at most three output blocks per dimension. The supremum of the input and output spectral factors on any such pair is bounded by the preceding inequality with $k\le3(6L+4)$. Each compressed multiplication has norm at most one. Block Cauchy–Schwarz on the finite neighboring offsets gives the asserted operator norm, including the finite product over $S$. Convolutions on unmarked bonds cancel. Shifted bonds outside $S$ have only their unitary contractions.

## The signed derivative with fixed smoothing

Place a fixed positive-density spatial grid of disjoint translates of the whole finite support, repeated in each slab, as in the [electric pressure argument](signed_electric_plaquette_transform.md). Use $K+vH$ on each copy. On its own bonds the relative operator is $I+vK^{-1/2}HK^{-1/2}$; the disjoint factors commute. They are positive on the physical Hilbert space for both signs of sufficiently small $v$. Gauge invariance follows from $O_L$ and the root average. The relative factors need not commute with $K$: writing the transfer in the electric representation puts their commuting product between $K^{1/2}$ on either side. At the tangent mass-independent electric multiplier, cyclicity moves its positive square root to the two ends of the remaining positive transfer. The same Schatten interpolation and tangent comparison as for the electric transform bound the source's log curvature below per site by a constant depending on $S,A,\alpha$. Repeated identical slabs give its first derivative equal to the mask density times the signed mixed expectation with kernel $H$.

The coordinate ratio $h$ for $H$ is the half sum of its two endpoint multiplications. On the marked bonds in $S$ it has factor $e^{(1-\alpha)\sum_{e\in S}Y_e}$, $Y_e=\beta(1-q_e)$. Its rotation ratios have stiffness $\alpha\beta$ on $S$ and $\beta$ on the other rotated bonds. Each orientation of the ratio is bounded by $\exp(C_\theta[1+\sum_{e\ {\rm rotated}}\sqrt{Y_e}])$. Multiplication costs no further factor. Use $1+vh+v^2h^2\ge3/4$ as the positive majorant. On the small-link open box the Wilson exponents and rotations have their uniform Gaussian replacements from the two separate source proofs. Replacing $O_L$ by $O$ costs at most $C_f/A$ times the positive envelope just displayed. One may bound the majorant directly by
$$
 1+v h_{\rm G}+C_f|v|\,b_{\rm G}/A+C v^2 b_{\rm G}^2
      +o(1)(|v|b_{\rm G}+v^2 b_{\rm G}^2),
$$
where $h_{\rm G}$ is the same half sum with the spatial function evaluated on its Gaussian face variables, $Y_e$ replaced by $|G_e|^2/2$, and the rotation log on bond $e$ replaced by $\alpha_e[-|\theta_e|^2/2+(\operatorname{Ad}_h\theta_e)\cdot G_e]$, with $\alpha_e=\alpha$ on $S$ and one elsewhere. Choose the positive Gaussian envelope $b_{\rm G}\ge |h_{\rm G}|$ by retaining the positive quadratic term and bounding the linear terms in absolute value. For the Taylor comparison, the last $o(1)$ is uniform in the marked copies and the chart: absolute spatial replacement errors tend uniformly to zero and the exponential factors incur multiplicative $1+o(1)$ errors. A sufficiently large fixed $C$ makes this whole upper polynomial positive for either sign of $v$.

Here the Gaussian block Hölder proof still has a finite exponent independent of $\beta$. For each fixed support including both endpoint families, the range of the restricted open-box curl equals the range of the finite face–edge incidence matrix on these faces and their edges. A right inverse on that range exists in finite dimension. Extend its edge potential by zero, take its curl on the whole box, and fix the tree by subtracting a gradient. This bounds the cost of prescribing the local curl by a fixed multiple of its norm, uniformly for each retained copy. Thus the block covariance has a uniformly positive least eigenvalue on its range. For the joint list of blocks each elementary face is repeated at most a fixed number of times, also on consecutive slabs. The list covariance consequently has bounded norm, by the curl projection bound. On the product of the local ranges it is dominated by a fixed multiple of the block diagonal covariance. The Gaussian Hölder interpolation from the electric transform now applies on these ranges. Choose $1-\alpha>0$ sufficiently small, depending only on this block exponent, the face multiplicities and support, so that the envelope has all the finitely many Gaussian moments required by the exponent (increase that exponent to an integer first). These moments are uniform also as $\alpha\uparrow1$. The Gaussian Hölder slope per marked copy is bounded above by
$$
         v\,\mathbb E h_{\rm G}+C_{f,\theta}|v|/A+O(v^2).
$$
The open-box covariances converge on spatially averaged retained copies as in the [one-slice proof](signed_spatial_curvature_law.md), using truncation and the uniform higher moments. Crossing copies in the sparse mask can occur only at a temporal box boundary. Their endpoint multiplications are bounded; the Wilson weights of the marked cross-slab temporal bonds absorb the entire positive envelope including its square with bounded cost per copy. For the small-box tail and the Pfaffian clipped-pressure estimate the same bound by an arbitrarily small fractional Wilson energy times $C^{V}$ holds on decreasing $1-\alpha$. The lower bound $(3/4)^V$ for the majorant still gives the needed energy estimate. Thus the upper comparison is relative to the true signed vacuum exactly as in the electric-source proof. Both secants, followed by $v\to0$, identify the smoothed mixed expectation to within $C_{f,\theta}/A$ of its indicated infinite Gaussian value. This error is independent of $\alpha$ near one; the semiconvexity constant may depend on $A,\alpha$ since $v$ is sent to zero first.

## Removing the smoothing on the original thermal trace

The unsymmetrized mixed insertion is a spatial multiplication at the endpoint and a bounded electric mark $D K_\alpha K^{-1}$ at its incident half step. Its expectation is real by the original coordinate integral. Conjugating the trace gives the reversed Hermitian half, so both give the same expectation. Changing $O_L$ to $O$ at this step costs at most $C_{f,\theta}/A$ by the [exact two-time trace inequality](signed_two_time_gauge_law.md). Replacing $D K_\alpha K^{-1}$ with $D$ costs at most
$$
 \|O\|
 \left[\omega_{\rm el}\!\left((K_\alpha K^{-1}-I)^2\right)\right]^{1/2},
$$
since the contraction $D$ commutes with the ratio. The positive electric thermal state $\omega_{\rm el}$ is the original one. Its joint spectral tightness at scale $d/\sqrt\beta$ and the uniform Bessel asymptotics on bounded scaled dimensions give the ratio on $S$ as
$$
 \prod_{e\in S}\alpha^{-3/2}
       \exp[-(1-\alpha)d_e^2/(2\alpha\beta)]+o(1).
$$
All ratios are bounded uniformly for $\alpha$ near one; first take the large-$N$ limsup and then $\alpha\uparrow1$ to get zero. The Gaussian mean converges by its own envelope bound. Finally send $A\to\infty$. For bounded continuous $f$, approximate in the single-slice Maxwell $L^2$ norm by bounded Lipschitz functions, use single-slice weak convergence also on the squared errors, and apply the same two-time inequality. This proves (1).

## A nonzero local mixed correlation

Take a spatial face $12$ at the root of an incident temporal face with axes $0,1$, and $f=\exp(-s\beta |v_{12}|^2/2)$, $s>0$. The modulus of their one-color covariance is
$$
 c=\int_{[-\pi,\pi]^4}
 \frac{(1-\cos p_2)(1-\cos p_0)}
      {2\sum_{\rho\ {\rm axes}}(1-\cos p_\rho)}
 \frac{d^4p}{(2\pi)^4}\ \ge\ \frac1{16}.
$$
Indeed the two forward curl rows share exactly the link direction $1$, so their product has modulus in the integral equal after parity integration to the displayed value; changing temporal orientation only reverses the sign. The denominator is at most sixteen and the integral of the numerator is one. The two one-color variances are both $1/2$. Gaussian square completion in the spatial vector in (1) gives, for one nonzero electric test $\theta$,
$$
 \lim_{N\to\infty}\langle f h_\beta\rangle_{m_N}
 =(1+s/2)^{-3/2}
   \exp\!\left[-\frac{|\theta|^2}{4}
          -\frac{s c^2|\theta|^2}{2(1+s/2)}\right].
$$
Its signed connected part tends to a strictly negative number, obtained by subtracting $(1+s/2)^{-3/2}e^{-|\theta|^2/4}$. This is a Gaussian correlation at fixed fine offsets.
