# Gauge-transported kernel and magnetic source at the shrinking Wilson scale

Keep $t=\beta^{-1/4}$, $m/t\to h$ and the positive gauge laws of [the singular density theorem](critical_mass_mesoscopic_weyl.md). Write $H_z=\gamma_5D_{m,z}$ for the Hermitian Wilson matrix. Let $y$ be any deterministic lattice displacement with $t y\to b\in\mathbb R^4$, using its centered coordinate representative. For the matrix entry mapping $x$ to $x+y$, let $T_z(x,x+y)$ transport its output back to $x$ along the coordinate-ordered path on the **original** gauge links with the original spin twist. For each continuous compactly supported scalar function $f$ on the real line,
$$
 \mathbb E\sup_z\frac1V\sum_{x\;\mathrm{sites}}
 \left\|t^{-4}T_z(x,x+y) f(H_z/t)(x+y,x)
 -\int_{\mathbb R^4}e^{ip\cdot b}
  f\!\left(\gamma_5(h+i\gamma\cdot p)\right)\frac{d^4p}{(2\pi)^4}
                  \otimes I_{\mathrm{color}}\right\|_1\longrightarrow0 .       \tag{1}
$$
Here $\|\cdot\|_1$ is the trace norm on the twelve spin and color components. The Fourier sign corresponds to a forward covariant shift acting on $e^{ikx}$ by $e^{ik_i}$. Compactly supported, bounded, piecewise continuous functions with finitely many jumps also obey (1). In particular for $0<a<c$, $f(v)=v^{-1}\mathbf1_{a<|v|\le c}$ measures the **original inverse restricted to this band**, at both matching sea and valence masses under the positive conditioning. Multiplying (1) on the right by $\gamma_5$ then gives the $t^{-3}$-scaled kernel of $\mathbf1_{at<|H_z|\le ct}H_z^{-1}\gamma_5$, with this band inverse defined even at zero modes.

**Finite frame approximation.** Use the normalized packets $v_{x,k,j}$ of [the counting proof](critical_mass_mesoscopic_weyl.md), with centers $x$, all periodic momenta $k$, and the twelve spin-color eigenvectors $j$ of the free Hermitian symbol at $k$. The identity is their rank-one sum with weight $1/V$. Initially let $f$ be Lipschitz, supported in $[-d,d]$. Let $Q$ be the subframe sum retaining $|\lambda(k)|\le t(d+1)$, with $\lambda(k)$ the free eigenvalue of that packet. Let $B_f$ be the same sum with weights $f(\lambda(k)/t)$. Thus $0\le Q\le I$. Decompose
$$
 f(H_z/t)-B_f=f(H_z/t)(I-Q)
 +\frac1V\sum_{x,k,j\;\mathrm{retained\ packets}}
       [(f(H_z/t)-f(\lambda(k)/t))v_{x,k,j}]v_{x,k,j}^* .             \tag{2}
$$
The trace norm of a rank-one operator is the product of its vector norms. The squared norm of the vector in brackets is bounded by $\operatorname{Lip}(f)^2$ times the squared eigenvector residual divided by $t^2$, by spectral calculus. From the [averaged residual bound (3)](critical_mass_mesoscopic_weyl.md), Cauchy–Schwarz and the free count through $t(d+1)$, the second term has expected trace norm divided by $Vt^4$ bounded in the upper limit by $C_f(L^{-1}+L\sqrt{e_n})$. The packet side is $R=\lfloor L/t\rfloor$ and $e_n$ is the squared curvature limit after $n$ smoothing steps. The bound applies to the supremum of norms in $z$ since the residual majorant is twist independent.

Let $P=\mathbf1_{|H_z|\le td}$. By Hilbert–Schmidt Cauchy–Schwarz and $(I-Q)^2\le I-Q$,
$$
 \|f(H_z/t)(I-Q)\|_1\le
 \|f\|_\infty\sqrt{\operatorname{Tr}P\ \operatorname{Tr}[P(I-Q)]}.
$$
For $0<s<d$, the free packets through $ts$ all enter $Q$. The mass they lose under $P$ is bounded by their squared residuals divided by $t^2(d-s)^2$. The normalized trace of $P$ converges in mean, uniformly in $z$, to the free count through $d$. Subtracting the mass captured by those packets therefore bounds the mean of $\operatorname{Tr}[P(I-Q)]/(Vt^4)$ by the difference of the two free counts plus $C_d(L^{-2}+L^2e_n)/(d-s)^2$ in the upper limit. If $d$ is below threshold the normalized trace of $P$ already tends to zero. Take $N\to\infty$, $n\to\infty$, $L\to\infty$, then $s\uparrow d$. Cauchy–Schwarz in expectation proves that (2) tends to zero in normalized mean trace norm in these iterated limits.

**A displaced kernel entry.** For any matrix $A$ on all sites, $\sum_x\|A(x+y,x)\|_1\le\|A\|_1$. Indeed test its trace against the direct sum of norming polar contractions for these blocks followed by the unitary shift. Thus (2) gives the same error bound for the selected blocks after multiplying by their unitary return transports.

The packet block $B_f(x+y,x)$ has Fourier factor $e^{ik\cdot y}$, two real bump factors, and transport between the two sites through the packet center in the smoothed links. Summing the free spectral factors over the twelve polarizations at fixed $k$ gives $f(\gamma_5D_m(k)/t)\otimes I_{\mathrm{color}}$ times the transport. For a center with both bumps nonzero, the triangular loop through that center and the direct ordered path lies in a contractible box of diameter $C R$ when $L>2(1+|b|)$. Its three coordinate paths are straight segments on successive axes. Commuting parallel runs past perpendicular runs and canceling backtracks fills it by at most $C R^2$ elementary squares. The flat twist cancels. After averaging over the physical sites, the mean chord error of that loop is at most $C R^2$ times the square root of the mean smoothed squared face chord per site. This estimate is uniform over the relative packet-center displacement. Replacing each of the $O(|y|)$ return bonds by the original transport adds mean chord at most $C_n |y|t^2=o(1)$ for fixed $n,L$. Here one uses unitary telescoping, the [fixed-step second moment](critical_mass_entropy_curvature_moments.md), and translation averaging. For the unmodified bump $w$ the sum of $|w(v)w(v+y)|$ over center offsets $v$ is at most one. Its signed sum differs from one by $\tfrac12\|w(\cdot+y)-w\|_2^2\le C|y|^2/R^2$. After the normalized sum over the retained momenta the additional upper-limit error is at most $C_f(L^2\sqrt{e_n}+|b|^2/L^2)$. In the same iterated limits it vanishes.

At this point the expression is the free momentum sum with factor $e^{ik\cdot y}$ and normalization $1/(Vt^4)$. The rescaling $k=tp$ as in the count gives (1). For continuous $f$, uniform approximation by Lipschitz functions on one fixed compact support costs their uniform error times its normalized spectral count. For finitely many jumps, cover each jump by a shrinking energy interval. Its normalized spectral count is bounded by the count in the corresponding absolute-value interval. The limiting free radial count is continuous, including at zero and the mass threshold. This proves the asserted extension and the band inverse formula.

**Complete magnetic spectator at one site.** For $y=0$ and $f=\mathbf1_{[-u,u]}$, (1) makes the local spectral density a scalar times identity, with scalar $(u^2-h^2)_+^2/(32\pi^2)$. For a translation-invariant positive law let $O(x)$ denote the four spin rows of the [complete spatial magnetic clover spectator divided by $g$](joint_microscopic_gluino_curvature.md). Its free Maxwell limit $O_{\rm M}$ uses the original four-leaf average on each plane. For each fixed $A>0$, multiplication by the squared bounded rows $O(x)^*O(x)\min(1,A^2/\|O(x)\|_{\rm HS}^2)$ is allowed in (1). Use factor one at a zero row. The clipped squared Hilbert–Schmidt norm tends in expectation to $\mathbb E\min(A^2,\|O_{\rm M}\|_{\rm HS}^2)$ by the microscopic curvature law. Since the physical weights are nonnegative, monotone convergence in the limiting Maxwell law yields the untruncated lower
$$
 \liminf_N t^{-4}\mathbb E\|O(0)\mathbf1_{|D_{m,z}|\le tu}\|_{\rm HS}^2
 \ge \frac{(u^2-h^2)_+^2}{32\pi^2}\,\mathbb E\|O_{\rm M}\|_{\rm HS}^2.       \tag{3}
$$
The equality $|H_z|=|D_{m,z}|$ follows from $H_z^2=D_{m,z}^*D_{m,z}$. In the expectation on the right the spin trace of $\Gamma_{ij}^*\Gamma_{kl}$ is four on equal ordered spatial planes and zero on distinct planes. There are three colors and three such planes. With $q_i=2\sin(k_i/2)$, the diagonal of the exact Maxwell two-cochain projection in plane $12$ is $(q_1^2+q_2^2)/\sum_{i\;\mathrm{axes}}q_i^2$ off the zero momentum. Averaging the four face-centered leaves multiplies the curl by $\cos(k_1/2)\cos(k_2/2)$. The prescribed microscopic normalization $F/g$ has one unit of Maxwell curvature per color. Hence
$$
 \mathbb E\|O_{\rm M}\|_{\rm HS}^2
 =36\int_{[-\pi,\pi]^4}\cos^2(k_1/2)\cos^2(k_2/2)
 \frac{q_1^2+q_2^2}{\sum_{i\;\mathrm{axes}}q_i^2}
 \frac{d^4k}{(2\pi)^4}>0 .
$$
Equation (3) measures the complete plane-summed physical spectator in the positive matched measure at the stated resolution. Its separation, spectral band and normalization enter before any physical Ward-mass fit.
