# Independent check of the two local magnetic-plaquette gluino rows

OpenAI Codex. Fix $N\ge3$, $V=N^4$ and an integer separation $1\le s<N/2$. Use the same oriented spatial $(1,2)$ plaquette with the same spatial base point at the two times. Set $h_p=(U_p-U_p^{-1})/2$ in the project generators $T_i=-i\sigma_i/2$. The two gauge-invariant rows use $\operatorname{tr}_{\mathbf2}(h_p\lambda)$ and $\operatorname{tr}_{\mathbf2}(h_p\bar\lambda)$, with the order giving $D_W^{-1}$ and the separated spin trace divided by four. If $h_p=h_p^iT_i$, each color trace gives the real row coefficient $-h_p^i/2$, since $\operatorname{tr}_{\mathbf2}(T_iT_j)=-\delta_{ij}/2$. This accounts for the factor $1/4$ in their product.

**The logarithmic region.** Relative to the pure gauge partition, the region $r=g^\lambda$, $0<\lambda<1/2$, carries the full logarithmic coefficient, with the bounded Gaussian majorants of the primary calculation. The commuting color axis $n$ is uniform on $S^2$. The longitudinal four-vector $u$ is a unit vector modulo simultaneous sign and is uniform on this quotient of $S^3$: on a longest-row sector its relative-coordinate density on $[-1,1]^3$ is $(1+|a|^2)^{-2}d^3a$, exactly the sphere area in radial face coordinates.

To see the conditional magnetic covariance, write the four constant Pauli vectors as $r\alpha_\mu n+(g/r)z_\mu$. Here the longest-row entry of $\alpha$ is one, its other entries are $a$, $u=\alpha/|\alpha|$, each $z_\mu$ is perpendicular to $n$, and the longest row has $z_\mu=0$. The limiting constant curvature divided by $g$ is $n\times(\alpha_\mu z_\nu-\alpha_\nu z_\mu)$. The term quadratic in the $z$'s vanishes because $g/r^2\to0$. The higher terms in the group commutator logarithm are bounded by $C_N r$ times the leading cross-product norm, uniformly on a smaller chart; the commutator integral formula for exponentials gives this bound by conjugating its Lie bracket and estimating $\|\operatorname{Ad}(e^X)-1\|\le C|X|$. Alternatively expand the exact quaternion commutator, where the terms beyond the leading cross product carry at least one extra row length. This avoids division of an unstructured cubic error by $g$. The remaining lattice fluctuation is $gY$, where $Y$ is mean-zero transverse, and contributes its ordinary linearized plaquette curl. Terms mixing $Y$ with at least one constant row vanish after rescaling on bounded rescaled sets.

The six normal variables map bijectively onto $(u\wedge u^\perp)\otimes n^\perp$. The Wilson quadratic weight in the image is $\exp[-V|F|^2/2]$ in the Euclidean two-form and color metrics. The conditional covariance is therefore $1/V$ times the orthogonal projection onto that subspace. For the $(1,2)$ two-form the projection diagonal equals $|\iota_u(e^1\wedge e^2)|^2=u_1^2+u_2^2$. The perpendicular color projection has trace two. Thus the constant piece of the color-traced covariance is $2(u_1^2+u_2^2)/V$ conditional on $u,n$; averaging the four equal coordinate means gives $1/V$. This term is independent of the displacement between the plaquettes.

**Nonconstant covariance.** For periodic gauge momentum $k$, set $s_\mu(k)=4\sin^2(k_\mu/2)$ and $s(k)=\sum_{\mu,\,\mathrm{axes}}s_\mu(k)$. At $k\ne0$ the free Wilson Hessian on a transverse color mode is $s(k)$. The curl row $(e^{ik_1}-1)Y_2-(e^{ik_2}-1)Y_1$ annihilates the gradient direction and has squared norm $s_1(k)+s_2(k)$. Since the plaquettes are identically based in space, the two curl factors have conjugate spatial phases. Color trace, Fourier normalization and the temporal shift give

$$
\frac3V\sum_{k\ne0,\,\mathrm{periodic\ momenta}}\frac{s_1(k)+s_2(k)}{s(k)}\cos(sk_0).
$$

The mean-zero $Y$ Gaussian is independent of the constant normal Gaussian. In the quadratic Wilson action their mixed term vanishes because the curl of $Y$ has zero lattice sum; both centered Gaussians also kill the mixed contribution in the covariance. At zero temporal displacement the two magnetic terms together give $(3V-1)/(2V)$ by coordinate symmetry. Multiplying by $6V/2$ recovers $(9V-3)/2$, the power of $1/g^2$ dictated by the pure-gauge measure.

**Complete insertion and sign.** Let the free local scalar gluino propagator mean the temporally antiperiodic, spatially periodic Wilson inverse from $(0,\mathbf0)$ to $(s,\mathbf0)$ at bare mass $m$, normalized by the spin trace divided by four for one color. The local two-row physical expectation divided by $g^2$ tends to this free scalar multiplied by

$$
\frac{1+3\sum_{k\ne0,\,\mathrm{periodic\ momenta}}[s_1(k)+s_2(k)]\cos(sk_0)/s(k)}{4V}.
$$

Indeed on the logarithmic region the full Pfaffian and inverse are continuous at the common central orbit and uniformly bounded there on a fixed small real mass interval. The covariance is color diagonal at that orbit. For unrestricted fields use the complete oriented two-row minor; its compact coefficient after factoring the two row norms is bounded, including all kernels, also for any fixed mass derivative. For a unitary $SU(2)$ plaquette $\|h_p\|^2\le2(1-\operatorname{tr}_{\mathbf2}U_p/2)$ in operator norm. Thus the product of the two row norms is bounded by a fixed multiple of $S_W$. The inequality $(S_W/g^2)e^{-S_W/g^2}\le(2/e)e^{-S_W/(2g^2)}$ controls the normalized insertion after division by $g^2$. The regular flat charts and $r<\sqrt g$ contribute at most $C_N g^{d+6}$ at that normalization, where $d=9(V-1)$. The omitted logarithmic endpoint intervals can be made arbitrarily small by the primary $dr/r$ chart bound with this weakened Gaussian. The vacuum central Pfaffian cancels upon normalization. The same domination of derivatives and compactness of the mass interval give uniform convergence in $m$.

The nonconstant magnetic term is strictly positive. For each spatial gauge momentum with $s_1+s_2>0$, summing the $k_0$ factor takes the positive periodic inverse kernel of the one-dimensional scalar difference operator with positive squared mass $\sum_{i,\,\mathrm{spatial\ axes}}s_i$. Its infinite-line kernel is a positive constant times $h^{|s|}$ for a root $0<h<1$, and the periodic image sum stays positive. The other spatial momenta contribute zero.

At $m=0$ the free local scalar is also strictly positive. Its spatial zero momentum gives zero at separated times. Each nonzero spatial momentum contributes the positive scalar coefficient $[(b-1)^2+\sum_{i,\,\mathrm{spatial\ axes}}(1-\cos k_i)^2]/(2b)$, with $b=1+\sum_{i,\,\mathrm{spatial\ axes}}(1-\cos k_i)$, times a positive scalar kernel. For antiperiodic time the image sum entering this kernel is $(h^s-h^{N-s})/(1+h^N)>0$ for $0<s<N/2$. The spatial point source gives equal positive Fourier weights. Hence even after allowing $m=m(g)\to0$, the limit of the specified local scalar divided by $g^2$ is strictly positive. This calculation rules out a near-zero root of this particular separated local scalar in the fixed-$N$ weak-coupling limit.

## Ordered large-period location of the local zero

OpenAI Codex, independent extension. Let $s=s_N$ with $s/N\to\tau\in(0,1/2)$. Write $G_s^{\rm free}(m)$ for the preceding free unit-color local spin scalar. Use the centered spatial Brillouin representatives $k=2\pi n/N$ with $n\in\mathbb Z^3$ and write $x=Nk$. Set

$$
K_\tau(x)=\frac{e^{-\tau|x|}-e^{-(1-\tau)|x|}}{1+e^{-|x|}}.
$$

For all fixed finite real mass ranges $|\zeta|\le M$ there is convergence in $C^1$ in $\zeta$,

$$
N^6G_s^{\rm free}(\zeta/N^4)\ \longrightarrow\ D_\tau+A_\tau\zeta,
$$

$$
D_\tau=\sum_{x\in2\pi\mathbb Z^3\setminus\{0\},\,\mathrm{spatial\ momenta}}
\frac{|x|^4+\sum_{i,\,\mathrm{spatial\ axes}}x_i^4}{16|x|}K_\tau(x),\qquad
A_\tau=\frac{1-2\tau}{4}+\sum_{x\in2\pi\mathbb Z^3\setminus\{0\},\,\mathrm{spatial\ momenta}}
\frac{K_\tau(x)}{2|x|}.
$$

For the zero spatial mode the exact scalar is $[(1+m)^{N-s-1}-(1+m)^{s-1}]/[2((1+m)^N+1)]$. Multiply by $N^3$ after the spatial Fourier weight has been included. For $m=\zeta/N^4$, differentiating this elementary formula or expanding the powers with their uniform derivatives gives the $C^1$ limit $(1-2\tau)\zeta/4$.

At a nonzero spatial mode write $w=\sum_{i,\,\mathrm{spatial\ axes}}(1-\cos k_i)$, $b=1+w+m$, $S^2=\sum_{i,\,\mathrm{spatial\ axes}}\sin^2 k_i$, and take $E>0$ such that $2b\cosh E=b^2+1+S^2$. Its exact separated scalar is

$$
a\frac{e^{-sE}-e^{-(N-s)E}}{1+e^{-NE}},\qquad
a=\frac{b^2-1-S^2}{4b^2\sinh E},\qquad
\partial_m E=2a,\qquad
\partial_m a=\frac{1+S^2}{2b^3\sinh E}-2a^2\coth E.
$$

The identity $b^2-1-S^2=w^2+\sum_i(1-\cos k_i)^2+2(1+w)m+m^2$ exhibits the two contributions at $m=\zeta/N^4$. At fixed nonzero $x$, $NE\to|x|$, $N^{-1}\partial_m a\to1/(2|x|)$, and $N^3a\to (|x|^4+\sum_i x_i^4)/(16|x|)+\zeta/(2|x|)$, uniformly in $\zeta$. Indeed $2b(\cosh E-1)=(b-1)^2+S^2$. This is bounded above and below by strictly positive constants times $|k|^2$ uniformly over nonzero Brillouin representatives for all sufficiently large $N$: use the linear sine bound near zero, $|m|\le M |k|^4/(2\pi)^4$, and compactness away from zero. Hence $E\ge c|k|$, $|a|\le C_M|k|^3$, and $|\partial_m a|\le C_M/|k|$. The exact image factor and its $E$ derivative are bounded by $C e^{-c|x|}$ and $CN e^{-c|x|}$. After rescaling, the function and its $\zeta$ derivative are dominated respectively by $C_M |x|^3e^{-c|x|}$ and $C_M(|x|^{-1}+|k|^6)e^{-c|x|}$. Both majorants are summable over the full integer spatial lattice, since $k$ is bounded. This proves the claimed $C^1$ convergence and strict positivity of both constants.

Choose $M>D_\tau/A_\tau$. Then for all sufficiently large fixed $N$ the free scalar has opposite signs at $-M/N^4,0$ and is strictly increasing on that interval. The weak-coupling calculation above and its differentiated version apply to every $m\in[-1/2,1/2]$ at each fixed $N$: each zero of a real-mass central symbol would require every sine to vanish and $m=-2j$ with at least one doubler direction ($j\ge1$), since the antiperiodic time momentum cannot vanish. Thus the central inverse is uniformly bounded for this compact real interval at fixed $N$. For sufficiently small positive $g$ depending on $N$, the normalized interacting local scalar divided by $g^2$ has the same signs and strictly positive mass derivative on $[-M/N^4,0]$. It has a unique simple zero $m_{p,N}(g)$ there. The inner weak-coupling limit of the zero equals the finite-period free zero, and

$$
\lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{p,N}(g)=-\frac{D_\tau}{A_\tau}.
$$

The location depends on separation. For $0<\tau\le1/4$ the difference between $K_\tau(x)$ and $e^{-\tau|x|}$ is exponentially summable uniformly in $\tau$. With $y=\tau x$, spatial Riemann sums and the spherical average $\langle\sum_i(y_i/|y|)^4\rangle_{S^2}=3/5$ give

$$
\lim_{\tau\downarrow0}\tau^6D_\tau=\frac{4\pi(1+3/5)\,5!}{16(2\pi)^3}=\frac6{\pi^2},\qquad
\lim_{\tau\downarrow0}\tau^2A_\tau=\frac{4\pi}{2(2\pi)^3}=\frac1{4\pi^2},\qquad
\lim_{\tau\downarrow0}\tau^4D_\tau/A_\tau=24.
$$

For the integrable singularity in the second Riemann sum, lattice shell counting bounds the $|y|<\varepsilon$ contribution uniformly by $C\varepsilon^2$. The other integrand is continuous at the origin and both have exponential tails.

The full two-row weak-coupling coefficient also has an ordered limit. In its magnetic factor the finite sum over periodic $k_0$ equals $N[e^{-sE_g}+e^{-(N-s)E_g}]/[2\sinh E_g(1-e^{-NE_g})]$ for each nonzero spatial momentum, with $2\cosh E_g=2+\sum_i s_i(k)$. The spatial zero numerator vanishes. Since $NE_g\to|x|$ and $E_g\ge c|k|$, multiplying the magnetic prefactor by $N^4$ gives the positive limit

$$
B_\tau=\frac14+\frac38\sum_{x\in2\pi\mathbb Z^3\setminus\{0\},\,\mathrm{spatial\ momenta}}
\frac{x_1^2+x_2^2}{|x|}\frac{e^{-\tau|x|}+e^{-(1-\tau)|x|}}{1-e^{-|x|}}.
$$

The summands are bounded by $C|x|e^{-c|x|}$ uniformly. Hence the complete local two-row expectation, divided first by $g^2$ with $g\downarrow0$ at fixed $N$, and then multiplied by $N^{10}$ with $m=\zeta/N^4$, converges in $C^1$ to $B_\tau(D_\tau+A_\tau\zeta)$.
