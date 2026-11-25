# First approach to a physical singular value at the matched Wilson sea mass

Use the compatible cubic sequence $V=N^4$, $\beta=4\log N/K$ at fixed $K>0$, a fixed $0<b<b_{\rm pole}$, and $\delta=A\sqrt{\log\beta/\beta}$ from [the shrinking-mass twist sweep](critical_mass_twist_mass_sweep.md). There is a deterministic real bare mass $m_N\in[-\delta,-b/\beta]$ and an event $\mathcal E_N$ on original gauge fields on which every real seam has positive physical Majorana Pfaffian, and every flat unitary twist $z$ satisfies
$$
           \frac{9+4\pi}{N}\le s_{\min}(D_{m_N,z})
                     \le\frac{11+12\pi}{N}.                          \tag{1}
$$
At each of the fifteen real seams $s$ with at least one antiperiodic direction, the actual signed sea at this *same* mass assigns $\mathcal E_N$ weight at least
$$
 \frac{1}{Z_{m_N,s}}\int_{\mathcal E_N} e^{-\beta E} P_{m_N,s}\,dU
                 \ \ge\ \frac{e^{-o(V)}}{2+N\delta}.                \tag{2}
$$
Here $P_{m,s}$ is the oriented Pfaffian, $Z_{m,s}$ its integrated vacuum and $o(V)/V\to0$. The fully periodic seam obeys the same unnormalized lower bound relative to its *mass-zero* partition. In particular the original positive first complementary comass on the physical spectral event satisfies, for each of the fifteen seams,
$$
 \frac{1}{Z_{m_N,s}}\int_{s_{\min}(D_{m_N,s})\le(11+12\pi)/N}
              e^{-\beta E} F_1(m_N,s)\,dU
       \ \ge\ \frac{N}{11+12\pi}\,\frac{e^{-o(V)}}{2+N\delta}.     \tag{3}
$$

**Stopping mass.** Work first in the mass-zero physical thermal probability. Its Pfaffian is nonnegative pointwise by accretivity and continuation from strictly positive mass. At one fixed real reference seam take the first mass, moving down from zero, at which the least singular value equals $(10+8\pi)/N$. Such a mass exists on the intersection of the mass-sweep event and the original [strict-subpole gap event](critical_mass_signed_half_plane.md), of probability tending to one. Indeed the sweep supplies an endpoint or intermediate mass with least singular value at most $(1+4\pi)/N$, while the entire interval $[-b/\beta,0]$ has gap $c_b/\beta>(10+8\pi)/N$ for large $N$. The singular values depend continuously on mass. Up to and including this first mass the gap at any twist is at least $(10+4\pi)/N$ by the norm cost $4\pi/N$ for changing the distributed twist. In particular all real Pfaffians are strictly positive there. Their mass-zero orientation follows from the strictly positive gap at zero on this event and continuation towards positive mass.

Choose the closest point on a mesh in $[-\delta,-b/\beta]$ with both endpoints, spacing at most $1/N$ and at most $2+N\delta$ points. Unit mass Lipschitz continuity preserves positivity along this last short segment and places every twisted least singular value in (1). Denote by $\mathcal E(m)$ the event imposing (1) at $m$ and positive Pfaffian at all sixteen seams. It is measurable because the twist torus is compact and all singular values are continuous in links and twists. The mesh events cover the preceding good event.

**Matched Pfaffian.** The [smoothed singular count](critical_mass_smoothed_dirac_count.md) gives an event of mass-zero probability tending to one and a deterministic $\eta_N\to0$ on which at every real seam the number of paired singular values $s_j(0,s)\le2\delta$ is at most $\eta_N V/\beta$. For example it suffices to apply its count to the reference seam at threshold $3\delta$, because $4\pi/N<\delta$ eventually. Also the fieldwise [accretive heat count](../mass_root/physical_low_rank.md) bounds the number at most $u$ by $C(1+V u^2)$ for $0<u\le1$: on the low singular subspace the half covariant Laplacian has quadratic form at most $u$, by taking the real part of the Wilson matrix. Dyadic summation down to $2\delta$ then gives
$$
        \sum_{\substack{j:\,s_j(0,s)>2\delta\\
                          \mathrm{singular\ pairs}}}s_j(0,s)^{-1}
                              \le C(V+\delta^{-1})\le C'V .            \tag{4}
$$
Intersect the two good events with this count event before selecting the mesh point. A deterministic $m_N$ has intersection of $\mathcal E(m_N)$ with the good set of mass-zero probability at least $(1-o(1))/(2+N\delta)$. At zero mass the sixteen seam probabilities [differ in total variation](critical_mass_subpole_signed_chessboard.md) by $Ce^{-c\beta^2}=o(N^{-1})$. The same intersection thus has that lower bound, with a possibly different $o(1)$, at every mass-zero seam.

On this intersection the ratio $P_{m_N,s}/P_{0,s}$ is the product of the ratios $s_j(m_N,s)/s_j(0,s)$ over the $6V$ Majorana pairs. If $s_j(0,s)>2\delta$, mass Lipschitz continuity bounds the logarithm below by $\log(1-\delta/s_j(0,s))\ge-2\delta/s_j(0,s)$. For every other pair the numerator exceeds $1/N$ and the denominator is at most $2\delta$. By (4) the product is bounded below by
$$
 \exp\!\left[-C V\delta-\frac{\eta_N V}{\beta}\log(2N\delta)\right]
                                    =e^{-o(V)},                        \tag{5}
$$
since $\log N=K\beta/4$. On the rest of $\mathcal E_N=\mathcal E(m_N)$ the matched Pfaffian is positive by the event's definition. Integrating (5) on the intersection therefore yields the bound relative to $Z_{0,s}$ at all sixteen seams.

For any seam with an antiperiodic direction choose such a direction as transfer time. The three spatial seam signs still give a self-adjoint positive spatial half Laplacian. Its [complementary-occupation eigenvalues](wilson_complex_sea_sector.md) are increasing in the real mass above $-1$. Positive congruence by the two shears and the gauge transfer factors gives ordered one-step operators; min–max and the ordinary thermal trace give $0<Z_{m_N,s}\le Z_{0,s}$. This proves (2). On the event (1) the cofactor comass is $F_1=P_{m_N,s}/s_{\min}(D_{m_N,s})$. Its integral also has nonnegative density off $\mathcal E_N$, proving (3). The estimate concerns a positive-orientation subset of the spectral event. Its subextensive logarithmic cost does not establish a polynomial lower bound or a nonzero overlap with the separated Ward rows.

**Curvature law at the matched event.** Write $\mu$ for the pure Wilson probability, $Z_{\rm g}$ for its partition, and $c$ for the original mass-zero limit of $V^{-1}\log(Z_{0,s}/Z_{\rm g})$. This limit is the same for the sixteen seams by the signed subpole partition comparison. At any of these seams condition the positive measure $P_{m_N,s}\mathbf1_{\mathcal E_N}\,d\mu$ by dividing by its own integral. Denote the resulting probability by $\nu$. The same conclusion below holds with $F_1(m_N,s)\mathbf1_{\mathcal E_N}\,d\mu$ in its place. For both probabilities
$$
                         V^{-1}H(\nu\mid\mu)\longrightarrow0,           \tag{6}
$$
where $H(\nu\mid\mu)=\int\log(d\nu/d\mu)\,d\nu$. Their fixed finite spacetime marginal laws of the $\sqrt\beta$-scaled, commonly transported plaquette vectors converge to the original three-color lattice Maxwell law. Their translation averages of any fixed bounded Lipschitz test of these vectors converge to its Maxwell mean in probability.

Indeed let $g=P_{m_N,s}\mathbf1_{\mathcal E_N}$ for the vacuum or $g=N^{-1}F_1(m_N,s)\mathbf1_{\mathcal E_N}$ for the cofactor. The factor $N^{-1}$ leaves its normalized conditional law unchanged. On the event the cofactor choice differs from the vacuum choice by $1/(Ns_{\min})$, bounded above and below by positive constants by (1). The lower bound relative to $Z_{0,s}$ gives $\log\int g\,d\mu\ge cV-o(V)$ also at the fully periodic seam. Both densities have $g\le C9^{6V}$ for large $N$. The pure half-stiffness comparison $\log[Z_{\rm g}(\beta/2)/Z_{\rm g}(\beta)]\le CV$ and Jensen's inequality now imply $\mathbb E_\nu E\le CV/\beta$, by inserting $e^{\beta E/2}$ into the normalized positive integral. The event, the spectrum and each real-seam orientation are translation invariant: translation in the uniform phase frame preserves the matrix up to site unitary conjugation, and movement of a real sign seam is a site change of basis with determinant one on the twelve Grassmann variables per site. Thus each translated local plaquette defect has mean $O(1/\beta)$ for either conditional law.

For fixed $r>0$, truncating the logarithm of each paired singular amplitude from below at $\log r$ gives an upper bound for $\log P_{m_N,s}$ on this positive event. Approximation of this *fixed continuous trace function* by a polynomial in $D^*D$, followed by the finite plaquette fillings of its closed hopping paths, gives the flat truncated limit after division by $V$, since $m_N\to0$ and the above local defect means tend to zero. The same upper applies to $\log g$ with $O(1)$ error on its support. The flat truncated limit tends to $c$ as $r\downarrow0$, by [the absolute-curvature pressure argument](full_absolute_curvature_law.md). The exact entropy identity
$$
 0\le V^{-1}H(\nu\mid\mu)
      =V^{-1}\mathbb E_\nu\log g -V^{-1}\log\int g\,d\mu
$$
proves (6). For every bounded Lipschitz local Maxwell test the pure translation-average deviation by a fixed amount has probability $\le e^{-c_fV}$ for a positive constant depending on the test and deviation, by the same source. Applying the entropy inequality to this binary event gives conditional probability at most $(H+\log2)/(c_fV)\to0$. Translation invariance and boundedness then give convergence of the one-copy mean, with the original root-color averaging for transported tensors. The conditioning here uses the explicit all-seam positive-orientation event, so the resulting expectation is an ordinary probability expectation at the matched mass.
