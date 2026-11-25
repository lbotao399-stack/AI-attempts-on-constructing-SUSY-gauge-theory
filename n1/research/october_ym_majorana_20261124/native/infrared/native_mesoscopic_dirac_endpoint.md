# Chiral Dirac spectral density at the native curvature scale

For both original periodic native actions take fine-cell units, $g^2=K/\log N$, $V=N^4$, and the sufficiently small admissibility threshold of the [native untruncated curvature theorem](native_microscopic_curvature_moments.md). Use its positive laws, in particular the actual massless vacuum and the complete exterior source laws to which that theorem applies. Let $n_{\pm,z}(b)$ count the complex singular values through $b$ of the original unshifted continuum adjoint Weyl operator of either indicated input chirality, including exact kernel multiplicities, at flat scalar spin twist $z\in U(1)^4$. For every fixed $u\ge0$,
$$
  \mathbb E\sup_z\left|
       \frac{n_{\pm,z}(u\sqrt g)}{Vg^2}-
                          \frac{3u^4}{16\pi^2}\right|\longrightarrow0 .
                                                                    \tag{1}
$$
The scalar spin twist is a valence probe throughout. The periodic gauge law and all its original weights are retained. The previous [native density comparison](../../../../gluino_spectral_density.md) assumed $g^2/b^4\to0$. Its count at the fixed-curvature scale $b=u\sqrt g$ now has the full coefficient. The physical spectral threshold is $u\sqrt g/a$ at fine spacing $a$.

**An averaged connection on the original bundle.** Write $\nabla$ for Craig's unshifted smooth connection on the reconstructed adjoint bundle and $F$ for its curvature in cell units. For $s\in\mathbb Z^4$ identify a section in the translated bundle at $x+s$ with one in the original bundle at $x$ by parallel transport on the segment $x+v s$, $0\le v\le1$. Pull back the translated connection by this identification to obtain $\nabla^{(s)}$ on the original bundle. It is unitary and preserves the original adjoint real structure. Its curvature is the transported $F(x+s)$. Write $A_s=\nabla^{(s)}-\nabla$. Differentiating the transport of a transverse covariant derivative along the segment gives an integral of the transported contraction of $F$ with $s$, and therefore
$$
       |A_s(x)|\le C |s|\int_0^1 |F(x+vs)|\,dv.                    \tag{2}
$$
This is an identity between connections on the same bundle, also in nonzero characteristic class. The trivial flat spin twist can be added identically to all these connections.

For fixed integer $n\ge1$ average $\nabla^{(s)}$ with equal weights over $s\in\{0,\ldots,n-1\}^4$. Denote the normalized finite average by an overbar, set $\nabla'=\nabla+\overline{A_s}$, and denote its curvature by $F'$. The exterior connection formula gives
$$
 F'=\overline{F^{(s)}}+\overline{A_s}\wedge\overline{A_s}
                                     -\overline{A_s\wedge A_s}.
                                                                    \tag{3}
$$
All matrix norms below use fixed finite equivalent fiber norms. The native local tree estimate bounds the supremum of $|F|$ on a unit cell by a fixed multiple of the neighboring fundamental plaquette chords. Squared chords scaled by $g^{-2}$ are uniformly integrable at a uniform root by the native curvature theorem. The unscaled cell supremum is uniformly bounded by admissibility and tends to zero in probability there. Consequently $g^{-2}$ times its fourth power has mean tending to zero. From (2), for each fixed $n$,
$$
 \frac1{Vg^2}\mathbb E\int
          \overline{|A_s|^4}\longrightarrow0 .                     \tag{4}
$$
This follows also by integrating Jensen's inequality in $x,v$ on the torus, so no pointwise law at a fixed nonlattice root is needed. The squared error term in (3) has the same bound.

The finite set of translated $F^{(s)}/g$ at a common cell point, in the frame at a uniform root, has the joint linearized limit of the native microscopic curls. For detail, in a fixed tree chart containing these cells and segments every link logarithm is a smooth function of finitely many transported plaquettes and tends to zero in probability. At first order the return transports multiply the zero curvature and hence do not contribute; the unshifted curvature in a fixed reference cell is the finite linear map of the plaquette array described in [the native microscopic proof](native_massless_microscopic_curvature.md). It is the same map at every integer translate. Its spatial coefficients are uniformly bounded on the cell. The local chord bound and uniform integrability above permit convergence of the squared $L^2$ cell norm in mean, including cross terms. The limiting stationary Gaussian plaquette spectrum has bounded Fourier covariance with respect to Lebesgue measure on the Brillouin torus. Applying this fixed linear map gives an absolutely continuous, integrable nonnegative trace density, after integrating the cell position. Averaging over the translation cube multiplies that density by
$$
       \left|n^{-4}\sum_{s\in\{0,\ldots,n-1\}^4\;\mathrm{translations}}
                                       e^{ik\cdot s}\right|^2 .
$$
The multiplier is bounded by one and tends to zero off $k=0$ modulo $2\pi$. Dominated convergence and (3)–(4) show
$$
 e_n:=\limsup_N (Vg^2)^{-1}\mathbb E\int |F'|^2\longrightarrow0
                                        \qquad(n\to\infty).          \tag{5}
$$

**Comparison of both squared spectra.** In one chirality at any twist let $D,D'$ be the Weyl operators for $\nabla,\nabla'$ and $L'=(\nabla')^*\nabla'$ the twisted covariant Laplacian. The continuum Weitzenböck formula gives $(D')^*D'\ge L'-C|F'|$. The difference $D-D'$ is bounded pointwise by $C|\overline{A_s}|$. For a fixed $0<\epsilon<1/4$ remove the negative spectral spaces of
$$
       \tfrac12 L'-C|F'|,\qquad
       \epsilon^2 L'-C|\overline{A_s}|^2 .
$$
The [four-dimensional heat-kernel counting inequality](../../../../chiral_spectral_count.md), applied after adding $N^{-2}$ to the Laplacian and the corresponding constant to the potential, bounds the total codimension by
$$
 C_\epsilon\left(1+\int |F'|^2+\int |\overline{A_s}|^4\right).
                                                                    \tag{6}
$$
The positive shift handles the constant mode on the torus. Unitary heat domination makes the bound uniform in $z$. On the common orthogonal complement, $\|\nabla'v\|\le\sqrt2\|D'v\|$ and $\|(D-D')v\|\le\epsilon\|\nabla'v\|$. Hence the two Dirac norms are bounded between the factors $1-\sqrt2\epsilon$ and $1+\sqrt2\epsilon$ of one another in the direction relative to $\|D'v\|$. Intersecting either right singular subspace with this common complement costs at most (6). In particular $n_{\pm,z}(b)$ is between the two smoothed counts at $b/(1+\sqrt2\epsilon)$ and $b/(1-\sqrt2\epsilon)$, subtracting and adding (6), respectively. No invariance of that complement under either Dirac operator is required.

For the smoothed connection alone the [native cube comparison](../../../../gluino_spectral_density.md) before replacing curvature by action gives, at each positive threshold $b$ and each twist, the error in its normalized count relative to $3/(16\pi^2)$ bounded by
$$
 C\left[\eta+(bL)^{-1}+
 \frac{L^4\int|F'|^2}{\eta^2 V}(1+(bL)^{-4})
                          +\frac{\int |F'|^2}{Vb^4}\right].
$$
Here $L$ is the side of its local Dirichlet/Neumann comparison cubes and $\eta$ their curvature cutoff. The proof uses only this smooth unitary connection and its curvature; the flat twists are removable on each cube. For a fixed $b=v\sqrt g$, $v>0$, choose the integer cube count with $bL\to H$ for any fixed $H\ge2$. This is possible since $Nb\to\infty$. Take expectations, $N\to\infty$, then $n\to\infty$ with $H,\eta,\epsilon$ fixed. By (4)–(6) both the curvature error and the lost fraction of ranks in the original comparison tend to zero. Send $H\to\infty$, $\eta\downarrow0$, and finally $\epsilon\downarrow0$. The deterministic bounds were twist independent and so establish mean absolute convergence of the supremum in (1). Both spin chiralities have six complex components, giving the stated prefactor. At $u=0$ use monotonicity and then $u\downarrow0$.

In particular the number of singular values at *any* $b_N=o(\sqrt g)$, including all obligatory zero modes under the applicable source laws, is $o(Vg^2)$ in averaged worst-twist count. At these smaller thresholds (1) gives this absolute upper, without a relative Weyl assertion at every prescribed sequence. Control of the first physical inverse-square moment and of saturated finite-source normalizations remains separate.
