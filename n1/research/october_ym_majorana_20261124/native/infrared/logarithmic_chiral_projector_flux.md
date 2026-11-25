# A squared-logarithmic face bound for the original sharp chiral density

Use all fields, phases, projections and signed discrepancy of [the local chiral flux theorem](local_chiral_projector_flux.md). For every fine cutoff $0<b\le1$, uniformly in the lattice, the right side of its (1) can be replaced by

$$
                    C(1+|\log b|)^2|\partial E|.                       \tag{1}
$$

The same replacement applies to the face-flux capacities. In particular, for physical Lipschitz tests the unnormalized signed error is at most $C N^3(1+|\log b|)^2\operatorname{Lip}(f)$ at fixed physical period. The estimate uses the original $L=\not D+2B^\dagger B$ and its finite site average $B$ on the full cutoff, including nontrivial bundles.

**Replacing the set by coarse boxes.** Choose an integer $R=\lceil C'(1+|\log b|)\rceil$, with its fixed coefficient chosen below. If $R>N/4$, the signed discrepancy vanishes on the full torus and each of its unit-cell masses is bounded absolutely by a constant. The torus $L^1$ Poincaré bound $\min(|E|,|E^c|)\le C N|\partial E|$ therefore suffices for (1). It follows from the coordinate-path counting below with the whole fine cube. Otherwise subdivide each fine coordinate interval into lengths in $[R,2R]$, using periodic boundaries. In each product box replace $1_E$ by its majority value, resolving ties by the same rule everywhere. Denote the resulting union by $E_R$. On each such box the number of altered cells is bounded by $C R$ times the number of its internal faces separating the two original colors. Indeed the sum of absolute deviations from the average bounds the smaller color count from above, and the discrete $L^1$ Poincaré inequality bounds that sum by $C R$ times the internal variation. For the latter inequality, average over all ordered pairs and change their four coordinates in a fixed order. A single internal face is used by at most $C R$ times the box volume many pair paths before division by that volume. The same estimate holds on the union of two adjacent boxes, which is a rectangle of bounded aspect ratio.

When neighboring majority labels differ, each original color occupies at least $cR^4$ sites in that union. Poincaré there forces at least $cR^3$ internal discordant faces. Each original face belongs to a bounded number of these neighboring unions. Thus the number of discordant coarse box faces is at most $C|\partial E|/R^3$. It follows that

$$
 |E\mathbin{\triangle}E_R|\le C R|\partial E|,\qquad
 |\partial E_R|\le C|\partial E|.
$$

The number of fine sites within distance $R$ plus any fixed stencil radius of the coarse interface is at most $C R|\partial E|$: each discordant coarse face contributes at most $C R^4$ such sites. The three local measures in the discrepancy have uniformly bounded unit-cell densities by admissibility and the time-one heat comparison. Thus replacing $E$ by $E_R$ costs at most $C R|\partial E|$. Convolve $1_{E_R}$ by the fixed fine bump from the flux theorem. Write $f$ for the resulting multiplier and $U$ for the union of fine cells in its fixed-width boundary layer. Its volume is at most $C|\partial E|$. Its radius-$R$ site neighborhood has size at most $C R|\partial E|$. The smoothing and the local time-one index transgression cost $C|\partial E|$.

**Local inverse estimates.** The [original uniform gap and finite support, §§2 and 5](../../../../fermion_refinement.md) imply that the norm of $L^{-1}$ from a unit cell $y$ to a cell $x$ is bounded by $C e^{-\kappa\operatorname{dist}(x,y)}$ for the fine periodic distance, uniformly in the field and phase. Indeed conjugation by the exponential of a small constant times any one-Lipschitz distance changes $L$ by a bounded perturbation of norm less than $1/(2\|L^{-1}\|)$. The same bound applies from a site $y$ to a continuum cell $x$ for $L^{-1}B^\dagger$ by the finite support of $B^\dagger$. All estimates below use the full Dirac space, with chiral band projections at the two ends.

In a positive-domain singular band $[s,2s]$ with $b\le s\le1$ truncate at the two endpoints $b,1$ as needed and denote its projections by $P_s,Q_s$. The polar isometry maps its positive chirality to the paired negative chirality. With $D$ the corresponding Weyl operator, $[D,f]$ is the restriction of $[\not D,f]$ and is bounded multiplication supported in $U$. Use the exact identity

$$
 P_s=2 L^{-1}B^\dagger B P_s + L^{-1}\not D P_s .
$$

In the first term keep only the intermediate sites within distance $R$ of $U$. After compression by $Q_s[\not D,f]$ the retained operator has rank at most $C R|\partial E|$, including the fixed site spin-color multiplicity. The omitted distant-site term has operator norm at most $Ce^{-\kappa'R}$. This follows from the cell-to-site exponential estimate by the two Schur sums over cells and sites, enlarging constants and reducing $\kappa'>0$ to absorb the polynomial counts on a four-dimensional torus. Furthermore, at each output cell $x$ of $U$ the omitted $L^{-1}B^\dagger B P_s$ has Hilbert–Schmidt norm at most $Ce^{-\kappa'R}$: sum the exponential cell-to-site bound against the Hilbert–Schmidt norm of each single-site row of $BP_s$, bounded by $\sqrt{12}$ by contraction. The factor $Q_s1_U$ has Hilbert–Schmidt norm at most $C\sqrt{|U|}$ by the uniform time-one diagonal and the band cutoff. Combining the cell squares on $U$ and using Schatten Cauchy–Schwarz, the omitted compressed term has trace norm at most $C|U| e^{-\kappa'R}$.

The second term of the identity has operator norm at most $Cs$ since $\|\not D P_s\|\le2s$. For its localized trace estimate, on every fine cell $y$ polar pairing gives

$$
 \|1_y\not D P_s\|_{\rm HS}^2\le4s^2\operatorname{Tr}(1_yQ_s)\le C s^2.
$$

The summable cell-to-cell inverse bound implies $\|1_x L^{-1}\not D P_s\|_{\rm HS}\le Cs$ on every fine cell $x$. Localizing the output to $U$ and the left projector to the same set as above gives a compressed trace norm at most $Cs|U|$. Choose $C'$ so $e^{-\kappa'R}\le b$. Both errors therefore have operator norm at most $Cs$ and total trace norm at most $Cs|U|$. Meanwhile the full compressed commutator has norm at most $4s$ from $\|Q_sD\|,\|DP_s\|\le2s$. The retained rank-$C R|\partial E|$ operator consequently has norm at most $Cs$. Altogether

$$
               s^{-1}\|Q_s[D,f]P_s\|_{1}\le C R|\partial E| .          \tag{2}
$$

Here the subscript $1$ is the trace norm. The heat-weighted polar pairing of each band costs at most the left side of (2). Summing the at most $C(1+|\log b|)$ dyadic bands gives (1).

For energies $\lambda\ge1$, put half of the time-one heat multiplier on each chirality and pair the residual inverse polar multiplier of norm at most one against the compressed commutator. The two localized heat factors have squared Hilbert–Schmidt norms at most $C|U|$ by the time-one diagonals. The entire high-energy part therefore costs at most $C|U|$. Below $b$ the change from heat to sharp weights costs at most $Cb|U|$ by the [low-band sharpening](local_chiral_projector_flux.md). Counting an endpoint in only one band gives the full discrepancy. Full and empty sets have zero discrepancy exactly. The cut calculation and cellwise integration by parts from the same theorem now give the stated flux and Lipschitz bounds with (1).

**Stretched-exponential singular energies and the actual massless tail.** For the partition supremum $X_N$ of the [mesoscopic theorem](local_chiral_projector_flux.md), let $B_N\ge1$ bound the sum of fine boundary faces of the partition parts. The same statement applies to any collection of such partitions. Summing (1) over a partition and using the full positive projector mass on the two chiralities gives, pointwise,

$$
                  4X_N\le n(b)+C B_N(1+|\log b|)^2.
$$

Given $x/B_N$ sufficiently large, choose $b=\exp[-c\sqrt{x/B_N}]$ with one small fixed positive $c$ so that the last boundary term is at most $x$. Thus throughout $X_N\ge x$ at least $3x$ original singular energies lie at or below that stretched-exponential threshold. This holds also for eigenvalue multiplicities and exact zero modes, on every admissible field.

Apply the [bordered finite-source bound](massless_finite_source_macroscopic_profile.md) to its full norm on this event. If $h_N\le x$, the small-singular exponent $(n(b)-h_N)_+/2$ is at least $x$. For sufficiently large $x/B_N$ absorb the fixed base factor $C$ in $(Cb)^x$ into half the exponential. The independent-Haar integral with the complete gauge action divided by the original massless partition costs at most $e^{C_K V}$ at $g_N^2=K/\log N$. Consequently the logarithm of the event norm integral relative to that same massless partition is bounded by

$$
 C_K V+C h_N+\tfrac12 h_N\log(1+t M_N^2)
              -c' x^{3/2}/\sqrt{B_N}.
$$

Dividing by the complete positive norm partition also gives this upper, since it dominates the true vacuum partition. In particular, for $x=uV/\log N$, any fixed $u>0$, $B_N\le V N^{-\xi}$, $0<\xi\le1$, and the row hypotheses in the mesoscopic theorem, the probability is at most

$$
        \exp\!\left[-c_u\frac{V N^{\xi/2}}{(\log N)^{3/2}}\right]
$$

for all sufficiently large $N$. It holds with the original massless vacuum denominator also for each individual ordered coefficient in absolute value: the factor $t^{-|I|/2}$ costs at most $e^{C_t h_N}$. For the source-free law take $h_N=0$. The stronger cutoff permits this explicit concentration rate when the partition is selected after seeing the gauge field.
