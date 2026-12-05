# The typical marked first inverse moment above a shrinking spectral threshold

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Input main 5a620493a0e5f4989ec6ce00855f7a285c111afc. Use the [original Wilson contour and endpoint projections](directional_massless_source_moments.md). For any supported field, including one with exact massless zero modes, write $R(z)=(z-H)^{-1}$ and define the capped mark on the positive edge $e$ by
$$
 T_e(h,z)=\operatorname{Tr}\!\big[
 P_e R(z)^*(|D|\vee h)^{-1}R(z)P_e\big],\qquad 0<h\le1.
$$
Here the spectral maximum replaces each singular value below $h$ by $h$. For the original zero-mass vacuum or the complete terminal insertion choose a uniformly translated edge of a prescribed orientation, with its location sampled independently of the field. If $h_N\to0$ and $\beta h_N\to\infty$ on the running family $\beta/\log N$ fixed positive, then
$$
 \lim_{N\to\infty}\mathbb E\sup_{z\in\Gamma}
 |T_e(h_N,z)-T^{\rm free}(0,z)|=0 .                                  \tag{1}
$$
In the translation-invariant vacuum the edge may be fixed. With $H(p)$ the free mass-one Wilson symbol, $\sigma(p)$ the scalar singular value of the free half-normalized overlap, and trace over the twelve spin-colour coordinates, the limit is
$$
 T^{\rm free}(0,z)=2\int_{[-\pi,\pi]^4}
 \frac{\operatorname{Tr}\big[(z-H(p))^{-*}(z-H(p))^{-1}\big]}
      {\sigma(p)}\,\frac{d^4p}{(2\pi)^4}.                              \tag{2}
$$
The star on the inverse denotes its Hermitian adjoint. The factor two counts the two endpoints. The integral is finite uniformly on $\Gamma$: the Wilson resolvent is uniformly bounded and the [free symbol](bulk_spectral_limit.md) has $\sigma(p)\ge c|p|$ near the origin and a positive lower bound away from it.

## Fixed cap

Fix $0<h<1$. On the gapped real Wilson bands the sign is uniformly approximable by polynomials, for example by the November binomial series. The map $x\mapsto1/\max(\sqrt{x},h)$ is continuous on $[0,1]$ and is uniformly approximable there by real polynomials. For $(z-H)^{-1}$ use polynomial approximation on the common compact real bands at each of finitely many $z$ in a net of $\Gamma$. The contour resolvent identity bounds its Lipschitz constant in $z$ by a common constant. These approximations in successive order give a uniform approximation to the trace defining $T_e(h,z)$ for fixed cap, with arbitrary prescribed error. Multiplying the polynomials costs finite constants for each chosen tolerance, including the fixed rank of $P_e$. In particular at a net point one obtains a finite sum of marked-site diagonal traces of fixed-length Wilson paths. The fixed chirality matrices in these paths do not change their support.

Choose a nonwrapping bounding box large enough for the paths and root its tree. In that frame every considered holonomy tends to identity in probability at a uniformly sampled box: its deviation is bounded by a fixed finite sum of face chords, and $\mathbb E E/N^4\le C/\beta$ under both the vacuum and terminal top laws. Unitarity makes the path traces bounded. The flat thermal line is locally trivial by a site sign, also at the seam. Gauge invariance of the trace therefore gives convergence in first absolute moment to the zero-field value at each net point. At finite polynomial degree the diagonal free path values equal those on the infinite lattice once no tested path wraps. The uniform approximations, the $z$-net and the common fixed-$h$ Lipschitz estimate give the same first-moment convergence for the supremum over $\Gamma$, with the free right side of (2) capped at $h$. [Energy law](running_energy_law.md) · [Positive-band source match](../november_majorana_transfer_20261201/adjoint_full_operator_audit.md)

## Remove the cap down to $h_N$

Eventually $h_N\le h$. The positive difference $W=(|D|\vee h_N)^{-1}-(|D|\vee h)^{-1}$ has
$$
 \frac{\operatorname{Tr} W}{N^4}
 =\int_{h_N}^h\frac{\#\{\sigma_i(D)\le s\}}{N^4}\,\frac{ds}{s^2}
 \le C\left(h^3+\frac{N^{-4}+E/N^4}{h_N}\right)
$$
by the [all-field plaquette count](plaquette_low_mode_count.md). This identity counts exact kernels with the two capped values. The analogous free infinite-volume integral is at most $Ch^3$ when the lower limit is zero, by the four-dimensional ball count.

For a periodic smooth function of the arclength parameter of the fixed circle with values in a Hilbert space, its squared supremum is bounded by a fixed multiple of the integrals of its squared norm and squared first derivative. This follows by starting at a point of at most its mean squared norm and integrating its derivative, then applying Cauchy–Schwarz. Apply it to $W^{1/2}R(z)P_e$ in Hilbert–Schmidt norm. Its derivative uses $-R(z)^2$ times the arclength derivative of $z$. At fixed orientation summing the $P_e$ over all translates gives exactly twice the identity. Thus after summing the two squared norms over translates and taking the contour integral the bound is at most $C\operatorname{Tr}W$, by cyclicity and the uniform resolvent bounds. In particular,
$$
 \mathbb E\sup_{z\in\Gamma}|T_e(h_N,z)-T_e(h,z)|
 \le C\left(h^3+\frac{N^{-4}+C/\beta}{h_N}\right).
$$
The same trace-norm calculation in Fourier coordinates controls the free mark difference by $Ch^3$. Take the large-$N$ limit at fixed $h$, then $h\downarrow0$, to prove (1).

For any deterministic edge sets, including sets growing with $N$, translate the whole set by one independent uniform lattice site. Linearity of expectation gives the same vanishing bound for the average of the absolute supremum errors over its edges, by taking the maximum over the four orientation estimates. No independence of edges is needed. For example, take $h_N=\log\beta/\beta$. In the [directional vacuum comparison](directional_massless_source_moments.md), the missing part of the local mark on an invertible reference is confined to singular values below this $h_N$: its exact correction is $\mathbf1_{(0,h_N)}(|D|)(|D|^{-1}-h_N^{-1})$ in the middle of the trace. Exact zero modes on a terminal sample are included in (1) with capped weight; testing an uncapped inverse still requires invertibility of the proposed neutral reference. For the terminal subspace the contribution of $\sigma\ge1/N$ to its compressed first inverse is at most $N$ deterministically. These estimates leave open the joint low-mode and exterior probability required for unconditioned normalization.
