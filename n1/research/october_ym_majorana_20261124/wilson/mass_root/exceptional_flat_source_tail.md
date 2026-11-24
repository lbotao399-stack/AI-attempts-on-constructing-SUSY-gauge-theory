# Interacting eight-mode source bound near a negative or singular history

OpenAI Codex. Fix a thermal torus with every fine period at least three and the original Wilson–Majorana ensemble on $|m|\le1$. Denote its smallest fine Wilson singular value by $s_m(U)$, and let $P_{m,2k}(U)$ be its complete unnormalized alternating $2k$-row source tensor, with unit-row norm. Use the original pure Wilson law for the average $\mathbb E$ and the original physical signed denominator $\mathbb E P_m$. All constants below may depend on the fixed torus and source degree. For sufficiently small $g>0$ and $0\le s\le s_0$,

$$
 \frac{\mathbb E[\|P_{m,2k}\|\,1_{\{s_m\le s\}}]}{\mathbb E P_m}
 \le \frac{C(s+g^2)^{4+\max(4-k,0)}}{\log(1/g)}
       e^{-c(|m|-C s)_+/g^2}+C e^{-c/g^2}.                         \tag{1}
$$

Here $x_+=\max(x,0)$. On the actual histories with negative original Pfaffian there is the stronger bound

$$
 \frac{\mathbb E[\|P_{m,2k}\|\,1_{\{P_m<0\}}]}{\mathbb E P_m}
 \le \frac{C g^{8+2\max(4-k,0)}}{\log(1/g)}e^{-c|m|/g^2}
       +C e^{-c/g^2}.                                               \tag{2}
$$

In particular $Z_{\rm abs}/Z_m-1$ has the right side of (2) with $k=0$ and an extra factor two. At any signed tuning $m=-b g^2$ with fixed $b>0$, the power of $g$ is sixteen for the vacuum, fourteen for two source rows, and eight after all eight near-zero coordinates are saturated.

**Normal directions and the physical eight-mode block.** By the [original flat spectrum](unpinned_local_mass.md), in this mass range every vanishing flat singular value occurs at $m=0$, at spatial holonomies in the center and temporal trace zero. These are finitely many regular flat angle points up to gauge. Indeed the free squared symbol is $m^2+2(m+1)W+2\sum_{i<j}(1-\cos k_i)(1-\cos k_j)$ and a zero here requires $m=0,k=0$ in the charged thermal sector. At each exceptional angle $\theta_*$ take the [smooth normal neighborhood](regular_flat_response.md) of its flat orbit. On a local section use the uniform Cartan representative at nearby angles $\theta$, followed by a right link increment $n$ orthogonal in the product Pauli metric to the flat tangents. Include the remaining orbit coordinates by gauge covariance. The flat tangent in each angle is a constant Cartan link variation in its own direction, so the sum of the Cartan component of $n$ along all links in each direction is zero.

In this uniform representative take the eight spin/color/momentum coordinates with vanishing free frequency at $\theta_*$. Their unitary projection is denoted by $P$. These are the four spins for each of the two transverse charges, with its own fixed Fourier label. The flat matrix preserves this subspace for every nearby $\theta,m$, and its complementary block has smallest singular value bounded below by a fixed positive constant. Inserting one transverse-color generator into a charged vector maps it into the neutral line or to zero. A Cartan generator preserves each transverse charge separately. Within a fixed charge, projecting its varying link coefficient back onto the same Fourier label takes its spatial and temporal average in each axis. Thus normality gives, identically on this chart,

$$
 P\,[\partial_n D_W(m)]_{n=0}\,P=0 .
$$

Backward hops have the same averages after a lattice translation; constant link phases and thermal signs are already diagonal in the charged Fourier modes. Both the scalar Wilson and the vector terms obey this cancellation. The real normal coordinates are unrestricted fluctuations of the original action.

After elimination of the invertible complementary block, the Schur complement on these eight coordinates differs from $P D_{\rm flat}(m,\theta)P$ by at most $C\|n\|^2$ in operator norm. Indeed the diagonal first variation vanishes, both off-diagonal blocks cost $C\|n\|$, and the complementary inverse remains bounded. The two triangular factors in Schur factorization and their inverses are uniformly bounded. On the critical subspace the four shifted momenta are $\pm2(\theta_\mu-\theta_{*,\mu})/N_\mu$; the sign reverses between the two charges. The smallest flat singular value there is bounded below by $c(|m|+|\theta-\theta_*|)$ and its largest is bounded above by $C(|m|+|\theta-\theta_*|)$ after shrinking the chart. These inequalities follow from the free scalar squared symbol above near $m=0$. Therefore a singular value $\le s$ implies

$$
 |m|+|\theta-\theta_*|\le C(s+\|n\|^2).
$$

For a negative Pfaffian use the actual continuous path of fields with normal displacement $u n$, $0\le u\le1$, at the same $m,\theta$. At its flat endpoint the oriented Pfaffian is nonnegative. A zero occurs on the path by continuity, including the possibility of a zero at $u=0$. The previous bound at that zero yields $|m|+|\theta-\theta_*|\le C\|n\|^2$, at the same angles and mass as the negative endpoint. The estimate has no restriction on the sign of the other histories.

**Saturated minors and integration.** On either event the endpoint Schur complement has norm $C(s+\|n\|^2)$, taking $s=0$ for the negative event. The two bounded triangular factors then give eight singular values at most $C(s+\|n\|^2)$ by the minimum principle for singular values. The unitary Majorana charge matrix preserves these singular values, and the antisymmetric matrix $CD_W$ has a unitary decomposition into two-dimensional skew blocks. A complementary Pfaffian with $2k$ rows deletes at most $k$ of the four small blocks from a nonzero product in this basis. Compactness bounds all the other blocks. Hence the full tensor norm is at most $C(s+\|n\|^2)^{\max(4-k,0)}$, including singular endpoints. At fixed $n$ the permitted angle ball has four-volume at most $C(s+\|n\|^2)^4$.

In each of these regular charts $S_W\ge c\|n\|^2$ and the orbit/angle/normal volume Jacobian is bounded above. Use orthonormal normal coordinates of rank $9V-3$, integrate the angles at fixed coordinate vector, and then scale $n=gz$. The condition $|m|\le C(s+\|n\|^2)$ gives the displayed exponential by retaining one half of the Gaussian for this restriction. The remainder integrates every moment of $z$. The result before normalization has the factor $g^{9V-3}(s+g^2)^{4+\max(4-k,0)}$. Outside these charts every flat away from the finite exceptional angle points is uniformly gapped on the compact mass region under consideration. It has a neighborhood free of negative Pfaffians and small singular values for suitably small fixed $s_0$, by continuity of the compact spectra and the positive flat orientation off the exceptional set. The remaining compact set disjoint from the flats has positive Wilson action. Its exponentially small contribution absorbs any fixed powers lost on normalization. Divide by the [original signed partition relative to Haar](thermal_center_limit.md), of order $g^{9V-3}\log(1/g)$ uniformly on this fixed volume. This proves (1)–(2). Growing-period control of the complementary inverse, chart constants and energy outside these neighborhoods is required to transfer the bounds to physical logarithmic refinement.

**Matching lower bound on the actual near-zero event.** Fix any $b_0>0$. There exist constants $0<c_0<C_0$ on this lattice such that for all $|m|\le b_0g^2$ and sufficiently small $g$, the true original gauge contribution with $s_m\le C_0g^2$ obeys

$$
 \frac{c g^{8+2\max(4-k,0)}}{\log(1/g)}
 \le
 \frac{\mathbb E[\|P_{m,2k}\|\,1_{\{s_m\le C_0g^2,\ P_m>0\}}]}
      {\mathbb E P_m}
 \le
 \frac{C g^{8+2\max(4-k,0)}}{\log(1/g)} .
$$

For the lower bound integrate a fixed patch of orbit coordinates, a fixed open ball of rescaled angles $(\theta-\theta_*)/g^2$ whose closure omits zero, and $\|n\|\le\epsilon g$ in the orthogonal normals. All these are subsets of the original compact integral. The eight free critical singular values on that ball are between positive constants times $g^2$, uniformly even at $m=0$, by the nonzero angular displacement. Take $\epsilon>0$ small enough to keep every one of the eight Schur singular values at least twice $c_0g^2$ on the path of normal displacements, using its quadratic remainder bound. The full triangular factors tend to the identity, and the other singular values stay bounded away from zero. Thus all eight physical small singular values lie between $c_0g^2$ and $C_0g^2$. The orientation stays positive along this path from an invertible flat. The complementary tensor comass equals the product of the largest $6V-k$ skew pair amplitudes, by choosing normalized rows in the unitary skew basis. It is bounded below by $c g^{2\max(4-k,0)}$ on this patch. Its angle volume costs $g^8$, its normal volume $g^{9V-3}$, and its Wilson Boltzmann factor is bounded below since $S_W\le C\|n\|^2$. This proves the lower estimate. For $k=0$ the lower bound is attained by a positive subset of the original signed vacuum. Negative-sign histories have not been assigned a lower bound.
