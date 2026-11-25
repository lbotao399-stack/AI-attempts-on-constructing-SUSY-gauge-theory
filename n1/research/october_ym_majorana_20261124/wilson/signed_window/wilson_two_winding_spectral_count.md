# Two winding coefficients and unique continuation for the full Wilson mass range

Use the original Hermitian adjoint Wilson matrix $H_m=\gamma_5D_m$ on any rectangular four-torus, with all original gauge fields and real spin seams. Let $V$ be its number of fine sites and let $n_0,n_1$ be its extents in any two distinct chosen axes. For every real mass in any fixed compact interval, including the doubler masses, every real energy $v$, and $0<h<1/2$, every field satisfies

$$
 \frac{\operatorname{Tr}\mathbf1_{[v-h,v+h]}(H_m)}{12V}
 \le \frac{C}{\log(1/h)}+C\left(\frac1{n_0}+\frac1{n_1}\right).
$$

The constant is uniform in the original field, spin seam and other two extents. Only these two periods must diverge for any weak limit of the normalized spectral counts to have no atoms. The [one-axis result](wilson_temporal_spectral_count.md) needs only one diverging period on $m>-1$.

**Two exact forward coefficients.** Insert scalar multipliers $w_j,w_j^{-1}$ into the forward and backward valence hops along axes $j=0,1$. These are auxiliary Laurent variables; at modulus one $H_m(w)$ is Hermitian. In $\det(D_m(w)-v\gamma_5)$ the highest $w_0$ power is at most $6V$. Its coefficient selects every minus-temporal-spin row forward, saturating all corresponding columns. Its modulus for fixed $|w_1|=1$ is the product of the determinants in modulus of the remaining plus-to-plus blocks, as in the single-axis calculation, and the overall forward determinant prefactor has modulus one. This Laurent coefficient exists as a polynomial in $w_1$, including when those blocks can be singular. The orthogonal half-spin projections are $P_j^\pm=(1\pm\gamma_j)/2$. Anticommutation of the two Clifford matrices gives exactly

$$
 P_0^+P_1^-P_0^+=\tfrac12 P_0^+.
$$

In the remaining $6V$ rows the highest possible forward spatial power $w_1^{6V}$ therefore selects minus one half of *one unitary covariant forward shift on the entire remaining subspace*. No backward term and no on-site column can contribute to this power. This proves the nonvanishing lexicographic coefficient on every gauge field,

$$
 \big|[w_1^{6V}][w_0^{6V}]\det(D_m(w)-v\gamma_5)\big|=2^{-6V}.
$$

Apply the one-variable Jensen leading-coefficient lower first in $w_0$, then to its leading Laurent coefficient in $w_1$. Multiplication by a Laurent monomial does not change the modulus on the circle. The exceptional zeros of that second one-variable polynomial have zero measure; equivalently obtain the inequalities at a single selected $w_1$, then a single selected $w_0$, by the maximum-modulus coefficient inequality, requiring no integrability. There is a unit-modulus pair with log determinant at least $-6V\log2$. If the original energy window meets the deterministic spectral enclosure, all factors $|\lambda-v|$ at the selected twist are at most a fixed $M>1$. Bounding each window factor by $h$ proves a log-count of at most $(12V\log M+6V\log2)/\log(M/h)$ at those twists. A scalar gauge change moves both twists to one seam in each direction. The rank of the two seam changes is at most $12V/n_0+12V/n_1$, by the two complementary half-spin directions at each seam. Hermitian interval interlacing gives the assertion. In particular the original eigenspace at any *single* energy has dimension at most that same rank, and the uniform lower log-product of singular factors holds after deleting that many smallest directions, with the discarded largest twisted factors bounded by $M$.

**Two-axis support.** Let $\psi$ be a unit spinor supported in a set lying in $L_j$ consecutive fine slices in each direction $j=0,1$, with at least two empty slices in each complementary arc. For $m,v$ in any fixed compact real ranges,

$$
                            \|(H_m-v)\psi\|\ge c e^{-C(L_0+L_1)} .
$$

Indeed allow real weights $w_1=s>1$, $w_0=t>1$ in the same valence matrix. In the two temporal half-spin blocks the minus-minus diagonal is $-t$ times a unitary plus a matrix of norm at most $C_M(1+s)$. The plus-plus diagonal is $-s/2$ times a unitary plus a remainder of norm at most $C_M(1+t^{-1})$, by the compressed Clifford identity. Both off-diagonal blocks have norm at most $C_M(1+s)$, since temporal hops preserve temporal spin. Here $M$ bounds the two compact parameters, and every spatial and temporal shift, including either spin seam, is unitary. Choose $s$ a sufficiently large $M$-dependent constant then $t$ sufficiently large in terms of $s,M$. The minus-minus inverse has norm at most $2/t$, and the correction to the plus-plus block on elimination is at most $2C_M^2(1+s)^2/t$. The plus Schur inverse and then the full inverse have uniformly bounded norm by a Neumann series. None of these estimates uses an inverse of the physical $B_t$.

Choose the two seams between consecutive empty slices. On the support of $\psi$ and its nearest-neighbor images the weighted equation agrees exactly with scalar conjugation by the coordinate weight $t^{-x_0}s^{-x_1}$ (equivalently use the reciprocal weight with the reciprocal shift convention). A seam discrepancy multiplies only a value of $\psi$ on one of its two empty faces and is zero. Over the support and its images the ratio of the largest to the smallest weight is at most $t^{L_0+2}s^{L_1+2}$. Apply the uniform weighted inverse estimate to the conjugated equation and use unitarity of $\gamma_5$. This gives the support bound even at $m=-4$, where a one-time-slice $B_t$ can have a kernel. Neither a spin-structure change in the gauge law nor a positive physical mass is required. These conclusions are about the measured Dirac matrix at each field; integration of its first source-weighted pairs remains separate.
