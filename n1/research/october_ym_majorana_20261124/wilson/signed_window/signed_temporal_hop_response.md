# A time-directed gluino hopping response at arbitrary vanishing Wilson mass

Use the original signed thermal Wilson–Majorana theory on $N^4$ with $g^2=K/\log N$ and an arbitrary real $m_N\to0$. Let $K_\gamma=\Psi S_\gamma$ be the [spatial curvature and path insertion](signed_magnetic_gluino_response.md) on every slice: $S_\gamma$ transports along a fixed spatial path of displacement $z$, and $\Psi$ is a real bounded Lipschitz, gauge-equivariant function of finitely many rooted spatial plaquette vectors $\sqrt\beta v$. Products of two scaled clovers are also allowed as below. Let $T_0$ be the actual forward temporal adjoint shift with the fermion seam sign and $P_-=(I-\gamma_0)/2$ its Wilson hopping projector. For $G=D_W(m_N)^{-1}$ interpret its signed expectation everywhere as the original two-field complementary minor divided by the vacuum. Then the separated forward-time hop satisfies
$$
 \lim_{N\to\infty}\frac1{4V}\left\langle\operatorname{Tr}(K_\gamma P_- T_0G)\right\rangle
 =\frac32\,\mathbb E_{\rm Maxwell}\!\left[\frac{\operatorname{tr}_{\rm adj}\Psi}{3}\right]
  \int_{[-\pi,\pi]^4}\cos(\boldsymbol p\cdot z)
   \frac{W(p)\cos p_0-\sin^2 p_0}{D(p)}\frac{d^4p}{(2\pi)^4}.         \tag{1}
$$
Here $V=N^4$, the unnormalized left trace sums all fine spin, color and positions, and $D,W$ use the [spatial bilinear convention](signed_spatial_gluino_bilinear.md). The actual gauge links on the time-directed hop are integrated. The backward hop with $(I+\gamma_0)/2$ has the same limit by temporal reflection.

**Exact lattice row.** The spatial part of the Wilson matrix is
$$
 B_{\rm sp}=(4+m)I-\tfrac12\sum_{j\;{\rm spatial\ axes}}
              [(I-\gamma_j)T_j+(I+\gamma_j)T_j^*].
$$
Then $D_W=B_{\rm sp}-P_-T_0-P_+T_0^*$ with $P_+=(I+\gamma_0)/2$. Multiplying $D_W G=I$ on the left by $P_-$ and taking the measured trace yields
$$
 \langle\operatorname{Tr} K_\gamma P_-T_0 G\rangle
 =\langle\operatorname{Tr}K_\gamma P_-B_{\rm sp}G\rangle
           -\langle\operatorname{Tr}K_\gamma P_-\rangle.             \tag{2}
$$
Before dividing by the partition this is a polynomial identity: multiply by the original Pfaffian on the invertible set and extend its cofactor identity to every gauge kernel. The last term is the exact contact, including a closed spatial path when $z=0$.

Reflection of the temporal coordinate preserves the Wilson action, Haar measure, spin seam up to a site-sign change, and the oriented physical Pfaffian. For the latter the reflected determinant equals the original one by conjugating the spinor with $\gamma_0\gamma_5$ and relabeling the reflected covariant shifts. The corresponding Pfaffians have identical squares as polynomials in $m$ and agree at large positive $m$, hence agree identically. In an equal-time trace with a spatial coefficient the reflection fixes all spatial gamma matrices and flips $\gamma_0$. Consequently the expectation of the $\gamma_0 B_{\rm sp}$ part on the right of (2) is zero at every cutoff. This step never treats a two-time observable as a positive measure.

The remaining spatial terms contain either the spin scalar times $K_\gamma,K_\gamma T_j,K_\gamma T_j^*$ or $\gamma_j$ times the two latter words. The Majorana transpose $C^{-1}G^TC=G$ makes the scalar trace equal to that with the symmetric part of its real color word. The vector trace equals that with the antisymmetric part because $C^{-1}\gamma_j^TC=-\gamma_j$. Thus each term is exactly among the already controlled original spatial responses, with the added spatial step concatenated **after** the original path. Each has the same factor $\mathbb E(\operatorname{tr}_{\rm adj}\Psi/3)$. When $z=0$ the positive spatial gauge law makes the bounded path holonomy in the contact tend to identity in mean; its remaining spatial curvature trace has the [Maxwell limit](signed_spatial_curvature_law.md). For the two-clover extension truncate the matrix equivariantly on the common spatial slice in each term of (2). The same-slice complete minor bound and uniform integrability of the plaquette deficits in the [mixed proof](signed_magnetic_gluino_response.md) remove every cutoff including the contact. This also defines and controls the original two-time expression through its exact identity at finite volume.

After these substitutions the right side of (2) equals its free Brillouin value times the single gauge factor. Equivalently use (2) in the free matrix, where $T_0=e^{ip_0}$ and the spin trace divided by four of $P_-G(p)$ is $(W+i\sin p_0)/(2D)$. Its real part after multiplying by $e^{ip_0}$ gives the displayed integrand, with the adjoint multiplicity three.

**A magnetic component of the first split endpoint.** Take $z=R e_3$, and let $\Psi$ be the outer product of $F_{12}(x)/g$ and the parallel-transported $F_{12}(x+z)/g$ along the straight spatial path, in that order. The color word in (1) now contracts one gluino at time $t$ with the time-transported gluino from $t+1$. Both original clovers stay on the $t$ slice, as in the first summand of the split current. The Maxwell factor becomes the single-color clover covariance, $1/(\pi^2R^4)+O(R^{-5})$. The scalar part $W\cos p_0/D$ has constant leading symbol $1/2$ at the origin; the difference from that constant has derivatives of order $j$ bounded by $C_j|p|^{2-j}$. The anisotropic leading symbol of the other part is $-p_0^2/|p|^2$, with the same order of residual. At $x=(0,0,0,R)$ its Fourier coefficient is $\partial_0^2[1/(4\pi^2|x|^2)]=-1/(2\pi^2 R^4)$. Smooth cutoff and dyadic Fourier integration by parts bound the residual by $C R^{-6}$. It follows that for these two original clovers
$$
 \lim_{R\to\infty} R^8\lim_{N\to\infty}\frac1{4V}
       \langle\operatorname{Tr}(K_\gamma P_-T_0G)\rangle
                         =-\frac{3}{4\pi^4}.                         \tag{3}
$$
The contact vanishes here for $R>0$. By the finite-radius diagonal argument the same convergence holds for every $R_N\to\infty$ below some trajectory-dependent divergent $L_N\le\sqrt N$. This is the actual projected one-temporal-link term at subphysical spatial distances; it leaves the full divergence and the other separated magnetic spectator times open.
