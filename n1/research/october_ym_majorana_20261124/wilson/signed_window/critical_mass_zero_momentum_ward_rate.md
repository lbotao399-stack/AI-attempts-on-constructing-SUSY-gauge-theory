# A power of the stiffness in the true zero-momentum Wilson Gram bound

In the [original zero-spatial-momentum Gram estimate](critical_mass_zero_momentum_ward_lower.md) fix $0<\alpha<2/15$, with $\beta=4\log N/K$ and $m=m_N\to0$ real. At **every prescribed mass**, for all large $N$,

$$
 \sup_{0\le t\le N-2d}\max_{j\;\mathrm{Gram\ eigenvalues}}
 |\log\lambda_j(G_N(t;m))|
          \le C_{K,\alpha,d} N^4(|m|+\beta^{-\alpha}).               \tag{1}
$$

This includes every fixed negative coefficient $m=-b g^2$, all three original reflected sources, the point-local version and the two zero-momentum parity projections of the full unsplit $\chi$. In the auxiliary short-gap test used to obtain (1) the **complete spatially summed signed two-point matrix** tends to its massless Maxwell–Wilson value even with a vanishing exterior gap. The proof uses the bounded spatial Fourier multiplier of a fixed-time Wilson inverse and the positive matrix of Fourier measures for the clovers.

**Shrinking exterior mass and uniform moments.** With $b$ the fixed number of marked times in the two source intervals, take $\mu=C_b |m|+\beta^{-\alpha}$, with $C_b$ sufficiently large. The [temporal telescoping inequality](critical_mass_full_reflected_ward_rank.md), retaining half of the temporal Wilson term, gives

$$
 H=(D+D^*)/2\ge c_b(W_0+\mu I).
$$

Indeed use the exterior mass and half the temporal quadratic form in that inequality; their combined lower is at least $c'_b\mu$ for small $\mu$. The marked negative part costs at most $|m|I$. Here $D$ uses the true gauge field with the two marked time slabs, and $W_0$ is its covariant temporal half-Laplacian. The Pfaffian on every history is positive. The log approximation for the seam comparison now has error at most $C N^4\mu^{-2}\exp(-c_bN\mu^2)$ by the series of $\log x$ at the upper spectral bound for $D^*D$. It tends to zero after any fixed power of $N$. Every plane contains a spatial axis with static mass, so its rotated positive thermal transfer gives the same uniform plaquette exponential moment as in the fixed-$\mu$ proof, including every location of the two marked layers. The fixed-link log-Pfaffian derivative is bounded by $C_b/\mu$. Its contribution to the rooted Haar equation after division by $\sqrt\beta$ tends to zero. The cube identity and rotated skew-transfer tests in the same proof thus give the full centered Maxwell law at every finite family of offsets, with all fixed moments. In particular each face chord has $L^p$ norm at most $C_p g$, and each clover divided by $g$ has bounded $L^p$ norm for fixed $p$ under the positive auxiliary gauge probability.

For rows $u$ supported on one time slice, even when they depend on the actual gauge field, factor $D^{-1}=H^{-1/2}(I+iJ)^{-1}H^{-1/2}$ with $J=J^*$. The temporal scalar walk bounds the diagonal time block of $(W_0+\mu I)^{-1}$ by $C[\mu^{-1/2}+(N\mu)^{-1}]I$: diagonalize the returning temporal holonomy or dominate its unitary path sum by the periodic scalar walk, then sum $(\mu+1-\cos k)^{-1}$ over the periodic momenta with normalized counting. Consequently, pointwise in the auxiliary gauge field,

$$
                  \|D^{-*}u\|\le C_b\mu^{-3/4}\|u\|.                \tag{2}
$$

The common seam is retained. Unitary changes of color frame preserve these estimates.

**A free fixed-time kernel estimate.** Write $G_f$ for the flat spatially translation-invariant Wilson inverse with this same layered mass. If the source time $\sigma$ is fixed in the finite set $S$ of marked times, its matrix kernel in spatial separation has

$$
 \sum_{\mathbf x\;\mathrm{spatial\ sites}}
       \|G_f(t,\mathbf x;\sigma,0)\|
 \le C_b(1+|\log\mu|)e^{-c\mu\operatorname{dist}(t,S)} .             \tag{3}
$$

First use a uniform positive mass $\mu$. At spatial momentum $k$ put $B=1+\mu+\sum_{j\;\mathrm{spatial\ axes}}(1-\cos k_j)$. Its energy satisfies $2 B(\cosh E-1)=(B-1)^2+\sum_{j\;\mathrm{spatial\ axes}}\sin^2 k_j$. The separated temporal Fourier transform of the inverse is $e^{-|t|E}$ times the bounded pole matrix constructed from $1/B$, $(B-\cosh E)/\sinh E$, $\sin k_j/\sinh E$ and the sign of $t$, by the [original Wilson pole formula](reflected_physical_ward_gram.md). At time zero the additional scalar contact is a bounded smooth multiple of $1/B$, as follows by replacing $B-\cos p_0$ with $(B-\cosh E)+(\cosh E-\cos p_0)$ in the numerator. On a dyadic momentum annulus of radius $v\ge\mu$ near the origin, $c v\le E\le C v$ and derivatives of $E$ of order $j\ge1$ are bounded by $C_j v^{1-j}$ by the displayed dispersion. The same statements hold with $v=\mu$ throughout the inner ball, while the remaining compact region has $E\ge c>0$. The bounded pole matrices on each cutoff piece have derivatives at most $C_jv^{-j}$. Derivatives falling on $e^{-|t|E}$ have the same bound times $e^{-c v |t|}$ after decreasing $c$. Four integrations by parts along a largest coordinate bound the spatial Fourier coefficients by $C v^3(1+v|\mathbf x|)^{-4}e^{-c v |t|}$. Their absolute sum is at most $C e^{-c v |t|}$. Summing the $O(1+|\log\mu|)$ pieces proves (3) on the uniform infinite time/spatial lattice. Antiperiodic image summation in time preserves the estimate since $N\mu\to\infty$; spatial periodization can only decrease its absolute spatial sum. The smooth time-zero contact obeys the same bound.

Now restrict this uniform-mass inverse to rows and columns in the $b$ marked sheets. Its maximum row sum in these time labels and spatial displacements is at most $C_b(1+|\log\mu|)$ by (3). The mass perturbation $m-\mu$ there has modulus at most $C_b\mu$. Its resolvent series on the marked sheets therefore converges with norm of the inverted factor at most two for large $N$. The first factor from $t$ to a marked sheet carries $e^{-c\mu\operatorname{dist}(t,S)}$. The remaining marked convolution costs the above row sum times $|m-\mu|$. This proves (3) for $G_f$. At each individual spatial momentum all entries of the uniform-mass inverse between fixed times are bounded by a numerical constant by the same pole formula and image sum. Applying the finite-sheet resolvent identity in that momentum gives the corresponding uniform bound for the layered inverse, with difference $O_b(|m-\mu|)$ there. Off any neighborhood of $k=0$ these multipliers converge uniformly to the massless infinite-time multipliers.

**The zero-momentum comparison.** Partition the four-torus into boxes of sides between $l$ and $2l$, where $l=\lceil g^{-2/3}\rceil$, with a uniform independent translation of the partition. In each box use its ordered coordinate tree color frame and an independent common Haar rotation at the root. In this frame write $D_f$ for the flat Wilson matrix with the same diagonal mass and spin seam. Each hopping difference in $D-D_f$ is a spin projection times the adjoint link chord, with the seam sign retained on both sides. On an internal edge the tree-frame chord is bounded by the sum of at most $C l$ elementary face chords: commute that edge past the later coordinate segments of its tree path. Its fourth moment norm for this fixed partition is therefore $O(lg)$. Each edge crosses a box boundary with probability $O(1/l)$ over the independent translation. The adjoint chord there is always bounded. For a clover coefficient $F_y$ divided by $g$, including any bounded local parallel transports and spin factor, this gives at each edge $e$, uniformly in all positions,

$$
 \big(\mathbb E[\|U'_e-I\|^2 |F_y|^2]\big)^{1/2}
            \le C(lg+l^{-1/2})\le C g^{1/3}.                       \tag{4}
$$

Here $U'_e$ is in the adjoint box frame. Apply fourth-moment Hölder at fixed internal edge and fixed partition. On the boundary condition first on the partition and use the uniform clover second moment there; the norm of the clover is unchanged by the frame. This proves (4) with the original plaquette orientations and offsets.

Each summed source term has its clover and fixed link transports collected into a row in the color fiber of its gluino at time $\sigma$. Write $v(y)=N^{-3/2}F_y$ on that sheet and analogously $u$ on the other sheet. Both have uniformly bounded expected squared norm. By (4), the triangle inequality in probability $L^2$ at each output site gives a bound $C N^{-3/2}g^{1/3}$ times the spatial kernel sum in (3) for each hop contribution to $(D-D_f)G_f v$. Sum its square over the $N^3$ spatial sites, then over time: the bounded number of marked sheets gives $\sum_t e^{-2c\mu\operatorname{dist}(t,S)}\le C_b/\mu$. Thus

$$
 \big(\mathbb E\|(D-D_f)G_f v\|^2\big)^{1/2}
       \le C_b g^{1/3}\mu^{-1/2}(1+|\log\mu|).
$$

The resolvent identity, (2) and Cauchy–Schwarz now give

$$
 |\mathbb E[u^*(D^{-1}-G_f)v]|
       \le C_b g^{1/3}\mu^{-5/4}(1+|\log\mu|)\longrightarrow0 .       \tag{5}
$$

Indeed $g^{1/3}=4^{1/6}\beta^{-1/6}$ and $(5/4)\alpha<1/6$. Spin contractions, the charge metric, and the finite collection of shifted time sheets do not change the estimate. For the point-local Gram one can instead use fixed-site inverse convergence: the form bound on $H$ also retains a fixed fraction of every spatial Wilson half-Laplacian, and the [local inverse proof and its cube average](microscopic_gluino.md) apply with gap $c_b\mu$ and $N^4\mu\to\infty$.

For the remaining $\mathbb E[u^*G_f v]$, take the spatial Fourier representation. The finite family of box-frame clover rows from the specified time sheets is spatially stationary, including the independent translated partition and Haar roots. Its positive matrix of spatial Fourier covariance measures is normalized so its Fourier coefficients are the actual two-site second moments. The diagonal total masses are bounded. At each fixed spatial displacement the two points lie in one box with probability tending to one. Within one box the fixed joined path differs from identity in mean fourth norm by $O(lg)$, and on the exceptional boundary event the fixed fourth moments suffice. The common Haar rotation makes the color tensor precisely the rotational average of the rooted two-point tensor. Hence all its Fourier coefficients converge to the corresponding Maxwell clover covariance entries, by the fixed-offset law above. Trigonometric polynomial density gives weak convergence of this matrix of measures on the spatial torus. Its limit has no atom at $k=0$: it is obtained by integrating the bounded four-dimensional Maxwell curl projection and clover multipliers in the temporal momentum. The bounded fixed-time Dirac multiplier converges uniformly off that point. Splitting off a small ball and bounding its matrix total variation by the sum of its positive diagonal masses proves convergence of the Fourier pairing to the actual full flat Maxwell–Wilson zero-momentum two-point function. This step controls the complete spatial sums with their relative phases.

The two free shells give a strictly positive minimum eigenvalue at the fixed test gap as in the [three-source proof](critical_mass_zero_momentum_ward_lower.md). Thus $c_0$ in its equation (5) is bounded below independently of $N$ for the present explicit $\mu$. Its transfer proof, which only uses the vacuum and source norms of the two homogeneous transfers after the short-gap input, gives log cost $C_d[N^4|m-\mu|+N^3+N\log N]$. Substitution proves (1) for every stated original gap. This rate concerns the signed propagation denominator and does not specify the signed mixing-column angle or the mass-numerator sign.
