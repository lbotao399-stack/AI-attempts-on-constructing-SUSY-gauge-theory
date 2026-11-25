# A matched two-spectator cofactor at diverging lattice time separation

Use the matched mass $m_N$ and positive-orientation subset of the [first-approach theorem](critical_mass_matched_first_approach.md), choosing its mesh point after adding the successful local frame event of [the magnetic spectator estimate](critical_mass_physical_spectator_overlap.md). This additional mass-zero condition costs at most $CN^{-8}$. The matched positive subset can be taken to be all fields satisfying the first-approach spectral bounds and positivity at all real seams, together with the local frame condition. It is translation invariant. Take $\delta=A/\sqrt\beta$ from the [smoothed reference estimate](critical_mass_smoothed_twist_interval.md) and
$$
             r_N=\lfloor c_1\delta^{-1/2}\rfloor ,
$$
with a sufficiently small fixed $c_1>0$, the original, undivided two-row cofactor measured by **two actual single-plane magnetic gluino-glue spectators** has the following bound. On every field in this subset, at every real seam $s$, its matrix between time slabs separated by at least $r_N$ fine steps has operator norm at least
$$
                  c g^{-2}N^{-6p} F_1(m_N,s),\qquad
                  p=12+144/K .                                     \tag{1}
$$
The matrix in (1) keeps only non-neighboring time-slab blocks of the complete cofactor in the original spectator rows. Here $F_1$ is the full one-complement comass at the matched mass. In particular some pair of spatial planes and some lattice displacement with circular temporal separation at least $r_N$ have a strictly positive absolute, original two-spectator cofactor integral at this matched mass. The physical distance lower $r_N/N$ tends to zero.

**Temporal variation of low right singular vectors.** Write $D=D_{m_N,s}$, $L=\mathbf1_{[0,\delta]}(|D|)$, and let $u\in L$ be any normalized vector. The Wilson real part is the half covariant Laplacian plus $m_N$, hence the sum over all oriented-forward axes and sites of the squared covariant differences is at most $2(\delta+|m_N|)\le4\delta$. If $a_t$ is the spatial spin-color norm of $u$ at time $t$, the unitary covariant time transport maps the next slice isometrically to the preceding one at each spatial site, including the real seam. The reverse triangle inequality gives
$$
 \sum_{t\;\mathrm{time\ slices}} |a_{t+1}-a_t|^2\le4\delta,qquad
 \max_t a_t^2\le\frac1N+
      \sum_{t\;\mathrm{time\ slices}}|a_{t+1}-a_t|(a_{t+1}+a_t)
                        \le\frac1N+4\sqrt\delta.                   \tag{2}
$$
For the first inequality in the second estimate start at a slice with $a_t^2\le1/N$ and use periodicity of these norms. Thus $\|\mathbf1_I L\|\le[|I|(N^{-1}+4\sqrt\delta)]^{1/2}$ for every time interval $I$.

Partition the time circle into consecutive intervals of lengths between $r_N$ and $2r_N$, with wraparound adjacency. Retain initially the inverse blocks $\mathbf1_I D^{-1}\mathbf1_J$ for the same or neighboring slabs. Since the high right singular projection satisfies $\|(I-L)D^{-1}\|\le1/\delta$, every such block has norm at most
$$
        [2r_N(N^{-1}+4\sqrt\delta)]^{1/2}\|D^{-1}\|+1/\delta.
$$
The entire retained matrix has norm at most three times this number, by the Schur bound on the matrix of block norms. On the matched subset $\|D^{-1}\|\ge N/(11+12\pi)$. Choose $c_1$ so that the first term after multiplying by three is less than $\|D^{-1}\|/4$ for all large $N$. The second term then costs less than another quarter because $N\delta\to\infty$. Consequently the complementary inverse with only non-neighboring blocks has norm at least $\|D^{-1}\|/2$. Every pair of sites in those blocks has circular time distance at least $r_N$.

**Inserting both physical rows.** Stack the four spin rows of all three local magnetic spectators over all sites into $\mathcal O$. This is a square $12V$-dimensional matrix between the spin-color space and the space of the original rows. By the [three-clover frame bound](critical_mass_physical_spectator_overlap.md) its minimum singular value is at least $c g^{-1}N^{-3p}$. The same lower holds for its transpose in the Majorana contraction. Write $P_{m_N,s}>0$ for the original matched Pfaffian and $C$ for charge conjugation in the convention of the original Ward rows. At an invertible field the undivided two-spectator tensor has matrix
$$
        P_{m_N,s}\,\mathcal O D^{-1} C^{-1}\mathcal O^T
$$
up to a fixed unitary spin factor on each output block for the barred spectator. The local matrices $\mathcal O$, $C^{-1}$ and $\mathcal O^T$ preserve every time slab. Taking their product with the complementary inverse is therefore exactly taking the complementary blocks of the full tensor. Since $C$ is unitary, multiplying the complementary inverse on both sides gives the claimed lower (1), using $F_1=P_{m_N,s}\|D^{-1}\|$. This estimate remains relative to the entire complementary comass on that field. It does not select source rows separately for each term before taking the cofactor.

For any of the fifteen seams with an antiperiodic direction the positive matched subset has normalized oriented weight at least $e^{-o(V)}/(2+N\delta)$. Its cofactor comass satisfies $F_1\ge N P_{m_N,s}/(11+12\pi)$. The sum of the absolute spin-block norms over all plane pairs and site pairs at circular time separation at least $r_N$ bounds the complementary matrix norm from above. After integration on the subset and division by $Z_{m_N,s}$, translation invariance makes this sum $V$ times the corresponding sum with one site at the origin. There are at most $9V$ remaining plane pairs and displacements. Some deterministic spatial plane pair $p_1,p_2$ and displacement $y_N$ with $d_{\rm time}(0,y_N)\ge r_N$ therefore obey
$$
 \frac{1}{Z_{m_N,s}}
 \int e^{-\beta E}
    \big\|\big[P_{m_N,s}\mathcal O D^{-1}C^{-1}\mathcal O^T
                 \big]_{(0,p_1),(y_N,p_2)}\big\|\,dU
 \ \ge\
    \frac{c g^{-2}N^{1-6p} e^{-o(V)}}{V^2(2+N\delta)}.             \tag{3}
$$
Away from the subset the integrand in (3) uses the original undivided polynomial cofactor, also at singular matrices; its norm is nonnegative. The torus seam changes introduced by translations can multiply a row by a spin sign, which preserves that norm. For the fully periodic seam the same argument gives the bound relative to the mass-zero vacuum. Equation (3) concerns the integral of the absolute spin-block norm. A lower bound on the coherent signed Ward two-point function at fixed physical time requires control of its cancellations.
