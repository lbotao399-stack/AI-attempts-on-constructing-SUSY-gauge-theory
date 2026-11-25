# Signed Wilson propagation with a common soft momentum at every vanishing mass

On the all-antiperiodic cubic Wilson lattice, $\beta=4\log N/K$ at fixed $K>0$, take any prescribed real $m_N\to0$, including the matched mass without its mask. Use the genuine normalized signed ensemble and the positive reflected pair of the complete six-plane mass spinor $\chi$, with its original clover divided by $g$. For spatial profile $f$ let $H_\pm(f,t)$ denote its spin-summed reflected self-pairing projected onto $P_\pm=(1\pm\gamma_0)/2$ at center separation $t$. The two insertions are disjoint in the estimates below. Each of the three following spatial choices has, for both parities and every fixed $0<\tau<1$,

$$
       N^{-1}\log H_\pm(f,\lfloor\tau N\rfloor)\longrightarrow0 :    \tag{1}
$$

* a single spatial point;
* the full constant profile $f(x)=N^{-3/2}$ in the fixed representative with the three spatial seams on the boundaries of $\{0,\ldots,N-1\}^3$;
* one normalized plane wave at an exact allowed spatial momentum $p_N\to0$ in fine lattice units. The same $p_N$ works for both parities and for all these observation times.

The odd field has antiperiodic spatial momenta $p_j=2\pi(n_j+1/2)/N$ modulo $2\pi$. The second profile is an exact unphased double spatial sum. It depends on the seam representative; it differs from the physical periodic-space translation eigenvector of momentum zero. Restoring a bare clover at each insertion multiplies the norms by $g^2$ and preserves (1).

**The point source and the complete reflected Gram.** At any fixed disjoint time separation and fixed spatial displacement, the [unrestricted microscopic Wick–Maxwell theorem](critical_mass_signed_local_wick.md) gives the free zero-temperature reflected correlators. This applies to both spin parities and also to the entire three-source point-local Gram of $\chi,\nabla^b T,\nabla^b S$ with their ordinary summed spin projections. In the positive thermal transfer of the all-antiperiodic ensemble the spatial seam signs merely change the spatial shifts. The spectral trace for a reflected open kernel is still a sum of nonnegative squared matrix elements times positive powers of two transfer eigenvalues. It is log convex in the center separation. At a fixed disjoint short gap and its time-reversed counterpart the local limit bounds this positive Gram above by $C I$. Thus the same upper holds between them by scalar log convexity applied to each combination of sources.

For the full three-source Gram the [two small opposite-momentum shells in the free calculation](reflected_physical_ward_gram.md) give $G_{\rm free}(l)\ge b_\eta e^{-\eta l}I$ for any $\eta>0$ with $b_\eta>0$ and every fixed disjoint $l$. Each temporal parity of $\chi$ likewise has positive free spectral weight on arbitrarily soft patches, as checked below. Choose $l$ large at fixed $\eta$ so the lower secant slope from the fixed short gap to $l$ is at least $-2\eta$ for all unit coefficient vectors on all sufficiently large cutoffs. This uses fixed-gap local convergence first. Log convexity extends that lower slope at all later separations. Sending $\eta\downarrow0$ proves (1) for the point and also gives $N^{-1}\log\lambda_j(G)\to0$ for each eigenvalue of the point-local three-source reflected Gram at every such physical time. These are signed thermal expectations.

**A joint momentum and transfer-energy measure.** Write $H_\pm(p,t)$ for a normalized plane wave with spatial momentum $p$, and fix a short disjoint center separation $t_0$. On the Brillouin torus times the positive half-line form the positive measure obtained from the spectral expansion of $N^{-3}\sum_{p\;\mathrm{allowed\ momenta}}H_+(p,t_0)$. Assign each summand its momentum $p$ and its positive eigenvalue ratio $y$, ordered so increasing the center separation by one multiplies this summand by $y$. The measure is finite with uniform mass, by spatial Fourier inversion at coincident spatial sites and the local upper. Its transform at any fixed spatial displacement $z$ and any nonnegative integer $j$ is

$$
 \int e^{ip\cdot z}y^j\,d\mu_N(p,y)
   =N^{-3}\sum_{p\;\mathrm{allowed\ momenta}}e^{ip\cdot z}H_+(p,t_0+j).
$$

By twisted spatial translations, the right side is the fixed-displacement signed correlator in a seam frame on its compact support. It tends by the local theorem to the corresponding free correlator. In particular all positive integer moments are uniformly bounded separately at each fixed order. The first gives tightness on the closed half-line including $y=0$, and the next higher moments give uniform integrability of each fixed order. Every limit therefore has these same Fourier/moment transforms. In the free time-separated contraction $y=e^{-(E_{\rm g}+E_{\rm f})}\in[0,1]$, where $E_{\rm g},E_{\rm f}$ are the original photon and Wilson positive-pole energies. The limiting scalar moments are bounded by the free total mass uniformly in their order. Hence every limit is supported in $[0,1]$. Fourier polynomials in $p$ and ordinary polynomials in $y$ are jointly dense in continuous functions on this compact product. The full joint measures converge weakly to the genuine free pole measure.

**A common mode.** For all sufficiently small fixed $a>0$ this limiting measure has mass at least $c a^7$ in $|p|<a$, $|\log y|<a$. Indeed choose the photon and gluino in independent three-dimensional balls centered at $s\hat3$ and $-s\hat3$, each of radius $c_0s$, with $s=c_1a$ for small fixed positive $c_0,c_1$. Their total momentum and energy lie inside these bounds by the free pole dispersion. At the pair of centers the leading mass-spinor amplitude for transverse polarization $\hat2$ is $2s\gamma_2\gamma_0u$ on a normalized Wilson pole spinor $u$. The involution $i\gamma_0\gamma_3$ has a definite eigenvalue on this output, so its $P_+$ and $P_-$ projections each retain one half of the leading squared norm. After dividing the amplitude by $s$ the exact pole expressions extend continuously in both scaled momenta on these balls down to $s=0$: the radial denominators are bounded away from zero in the scaled variables. Thus a fixed polarization and spin subspace contributes squared norm at least $c s^2$ throughout smaller balls. The Maxwell pole density is $(2\sinh E_{\rm g})^{-1}\ge c/s$, the nonzero Wilson pole residue is bounded below by a positive constant, and the fixed short-gap factor is bounded below. The six-dimensional momentum volume is $c s^6$, proving the claimed $a^7$ lower.

By weak convergence the finite positive measure in that same open region is at least $c a^7/2$ for all sufficiently large $N$ at this fixed $a$. There are at most $C N^3a^3$ allowed momenta there. At one such momentum the unaveraged spectral mass at $t_0$, restricted to $|\log y|<a$, is therefore at least $c' a^4$. All these summands are nonnegative, and the same eigenstate pairs propagate at all times. Consequently at this one momentum

$$
 H_+(p,t)\ge c' a^4 e^{-a|t-t_0|}
$$

at every disjoint interior gap. The [temporal site reflection](thermal_antipode_ward_rank.md) of the full spinor conjugates by $i\gamma_5\gamma_0$, interchanges the temporal parities and takes $t$ to $N-t$ with the thermal spin sign. It leaves spatial sites fixed, hence preserves the two plane-wave phase factors and their contractions. Thus $H_-(p,t)=H_+(p,N-t)$ at the same $p$; equivalently one can combine the reflected identity with spatial inversion in a conjugated-profile convention. Both branches are bounded below by $c' a^4e^{-aN}$ throughout the interior. The point-local upper and positivity of the momentum sum bound each $H_\pm(p,t)$ above by $C N^3$. Choose $a=a_N\downarrow0$ stepwise sufficiently slowly that all the preceding fixed-$a$ conclusions hold and $|\log a_N|=o(N)$. The chosen single $p_N$ then proves (1) for both parities at every interior physical fraction. The theorem does not impose a rate on $p_N$ in physical momentum units.

**Exact constant profile.** In the fixed boundary-seam representative the squared overlap of $N^{-3/2}$ with each normalized antiperiodic plane wave is

$$
 w(p)=\prod_{j\;\mathrm{spatial\ axes}}
       \frac{1}{N^2\sin^2(p_j/2)}\ge N^{-6},\qquad
 \sum_{p\;\mathrm{allowed\ momenta}}w(p)=1 .
$$

The formula follows by summing the three geometric series with $e^{iNp_j}=-1$. Twisted translation invariance diagonalizes the reflected two-spinor form in this orthonormal basis. The unphased double spatial sum is therefore bounded below by $N^{-6}\sum_p H_\pm(p,t)$, equal to $N^{-3}$ times the point-local parity norm. Its upper follows from $H_\pm(p,t)\le C N^3$. The same inequalities in quadratic form order apply to the full three-source reflected Gram. This proves (1) for the literal constant profile at every cutoff, with all spatial sites included. Neither this profile nor the selected all-antiperiodic eigenmomentum changes the sea to the one-antiperiodic physical spin structure.
