# Reflected native gauge observables at fixed physical times

Use either periodic native massless vacuum at fixed physical period $\ell$, spacing $a=\ell/N$, and $\beta=\log N/K$. On each spatial translate $x$ at a time $t$ take a bounded continuous function $X(t,x)$ of a fixed finite stencil of the original $\sqrt\beta$-scaled, rooted plaquette curvatures. Require invariance under simultaneous adjoint color rotations. Fixed finite paths may transport the plaquettes to their root. Let $m_X$ denote the expectation of this same function of the [three-color microscopic Gaussian](native_massless_microscopic_curvature.md). For a fixed smooth spatial weight $w$ on the physical three-torus define the actual gauge observable

$$
 A_N(t,w)=a^3\sum_{x\;\mathrm{spatial\ sites}} w(ax) X(t,x).
$$

For any sequence of lattice times $t_N$, including exact slice approximants to each fixed physical time,

$$
 A_N(t_N,w)\longrightarrow m_X\int_{T^3} w(y)\,d^3y
                       \quad\text{in }L^2\text{ of the true vacuum}.    \tag{1}
$$

This applies jointly to any finite number of weights, stencils and prescribed times. For any bounded continuous complex cylinder word $F$ in these smeared variables at fixed positive physical times less than $\ell/2$, evaluate $F_*$ on their deterministic limits in (1). With either native site or link time reflection $\Theta$ and complex conjugation of the reflected word,

$$
 \lim_N\langle(\Theta F)G\rangle_{g,0}=\overline{F_*}G_* .             \tag{2}
$$

The same limit holds for products and finite linear combinations of the specified gauge observables, including at coincident times within a word. For all fixed finite test families the reflected Gram converges entrywise to a positive semidefinite rank-at-most-one matrix.

**Spatial averaging.** For a positive integer $L$ let $Q_L=\{0,\ldots,L-1\}^3$ and use the vacuum expectation to define

$$
 d_N(L)^2=\left\langle\left|\frac1{L^3}
          \sum_{u\in Q_L\;\mathrm{spatial\ offsets}}X(0,u)-m_X\right|^2\right\rangle_{g,0}.
$$

For a stencil at any time, spatial and temporal translations preserve the original vacuum measure. Replace $X(t,x)$ in $A_N$ by its average over $x+Q_L$. By translating back the shifted spatial weights, their summed absolute change including $a^3$ is at most $C_{w,\ell}aL$ for $L\le N/4$. Minkowski's inequality for the averaged variables and the ordinary Riemann sum for $w$ then give the finite-cutoff bound

$$
 \left\|A_N(t,w)-m_X\int w\right\|_2
 \le C_{w,\ell}\big[(1+\|X\|_\infty)a(L+1)+d_N(L)\big] .             \tag{3}
$$

For fixed $L$, the [actual local law](native_massless_microscopic_curvature.md) at a specified root identifies the limit of $d_N(L)^2$ with the corresponding Gaussian block variance. The stencil scalars are individually color invariant, so their roots can be connected with fixed finite paths without altering any term. Every elementary cross-covariance tends to zero as a purely spatial displacement tends to infinity: each is a Fourier coefficient of the bounded matrix $d(k)H_g(k)^+d(k)^\dagger$. The joint Gaussian finite-stencil law consequently tends to the product law at such displacements. Thus $\operatorname{Cov}(X(0,0),\overline{X(0,u)})\to0$ in that infinite-lattice law. Among pairs of points in $Q_L$ the fraction within fixed distance $R$ is at most $C(1+R)^3/L^3$. Splitting the double covariance sum at $R$ proves that the Gaussian block variance tends to zero. Taking $N\to\infty$ and then $L\to\infty$ in (3) proves (1) on a full simultaneous physical logarithmic sequence. The bound is independent of $t$.

**Reflection.** On a reflected link replace each fine oriented face and path by its reflected counterpart, reversing its orientation as prescribed. The two native flat Hessians are equal and time-reflection covariant in their Pauli and coordinate metrics, as in the [native Gaussian symmetry calculation, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a653ce4d07aa0460e0c5a172e780ac75ce9a908/n1/research/compact_reflection/README.md). Therefore the reflected microscopic function has mean $\overline{m_X}$, with its test weights conjugated. Applying (3) to the original and reflected stencils gives (1) for both families. The macroscopic smear variables are uniformly bounded, so uniform continuity on their common compact range passes (1) to every fixed continuous cylinder word. Cauchy–Schwarz now gives (2). In particular for Lipschitz cylinder words their reflected quadratic forms have negative real part bounded below by minus a constant times the sum of the errors on the right of (3) for their constituent reflected and unreflected stencils; these errors can be made arbitrarily small in the indicated order.

The supports of these observables may remain in prescribed disjoint physical spatial patches and at fixed nonzero physical distance from the reflection boundaries. The result retains bounded gauge functions distributed over each slice with the stated spatial normalization. All centered observables in this algebra converge to zero. Gluino rows and physical local-field normalizations that magnify spatial fluctuations require further estimates for B02.
