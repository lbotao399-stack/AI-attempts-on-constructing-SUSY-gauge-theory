# A localized physical cell source suppresses large topological charges

Use either native action with its periodic fundamental gauge field, the covariant cell average $B$, $V=N^4$ fine sites and $g^2=K/\log N$ for fixed $K>0$. At one fine site $x_0$ use the [localized instanton source](local_instanton_source.md) with weight $w_x=e^{-\mu d(x,x_0)}$, where $d$ is the periodic graph distance in fine cells and $\mu>0$ lies in the locality range of that theorem. Apply opposite positive chiral strengths $t_-=e^{z/(2g^2)}$ and $t_+=e^{-z/(2g^2)}$ to its two scalar bilinears for fixed real $z$. Write $Z_w(z;A)$ for their full original gauge and source integral in the integer charges $A$, $Z_w(z)$ for its unrestricted value, and $Z_0(g)$ for the true source-free massless partition. The two chiral projections act on the original four spin and three adjoint color rows per fine site.

For every fixed $z$, the extensive pressure is zero. Nevertheless on the one-instanton action scale every supercritical tilt has an unbounded response:
$$
 \lim_{N\to\infty}\frac{g^2}{V}\log\frac{Z_w(z)}{Z_0(g)}=0,
 \qquad
 \lim_{N\to\infty}g^2\log\frac{Z_w(z)}{Z_0(g)}=+\infty
 \quad (|z|>8\pi^2).
 \tag{1}
$$
For every positive integer threshold $Q_N$ with $Q_N/V^{4/5}\to\infty$,
$$
 \limsup_{N\to\infty}\frac1{Q_N^{5/4}}
 \log\frac{Z_w(z;\{|q|\ge Q_N\})}{Z_0(g)}\le-\frac{16\mu}{5}.
 \tag{2}
$$
The same upper bound holds under the normalized positive source law $Z_w(z;\cdot)/Z_w(z)$. The threshold in (2) is smaller than $Vg^2$ on this trajectory.

**Number of source rows forced by chirality.** On charge $q$, the difference of the numbers of negative and positive elementary rows in every nonzero coefficient of the contact-corrected physical polynomial is $4q$. This follows directly by saturating both chiral kernels and using the opposite-chirality covariance on their orthogonal complements. Inserting $w$ commutes with both projections. Thus the number of bilinears of the two chiralities differs by $2q$, and the exact scalar evaluation at $t_-,t_+$ is $e^{zq/g^2}$ times that at unit strengths. The latter is the full exterior Hilbert norm at radius one, including the primed determinant on saturated fields. Every integrand is nonnegative. The contribution at $q=0$ dominates the ordinary massless vacuum by its degree-zero coefficient, so $Z_w(z)\ge Z_0(g)$. [Chiral selection](axial_source_pressure.md) · [Exact positive source norm](../../../stage30_20261124/infrared/full_source_mass_envelope.md)

For $j=|q|>0$ every ordered coefficient must use at least $4j$ distinct rows of the majority chirality, of which there are six per site. On all the other rows $w\le1$. Write $D_N(j)$ for the sum of the smallest $4j$ entries in the list of distances $d(x,x_0)$ repeated six times per site. The coefficientwise map on rows therefore gives the pointwise norm bound
$$
             \|P_{wB}\|_1\le e^{-\mu D_N(j)}\|P_B\|_1 .
 \tag{3}
$$
If $4j>6V$ the cell polynomial itself is zero. The sorted-list identity and the number of signed lattice displacements give
$$
 D_N(j)=\sum_{\substack{r\ge0\\\mathrm{integer\ radii}}}
      (4j-6\#\{x:d(x,x_0)\le r\})_+,
 \qquad
 \#\{x:d(x,x_0)\le r\}\le
 \sum_{\substack{0\le h\le4\\\mathrm{nonzero\ coordinate\ counts}}}
       2^h {4\choose h}{r\choose h}.
$$
The right-hand count is exact on the cover, by choosing the $h$ signed coordinate axes and their positive magnitudes with sum at most $r$. Its leading term is $2r^4/3$. Thus six times this count is at most $4(r+C)^4$ with an absolute $C$. Comparing the nonincreasing positive-part sum to its integral from zero to infinity yields
$$
 D_N(j)\ge \tfrac{16}{5}j^{5/4}-C'j .
 \tag{4}
$$
For $j\to\infty$ with $j/V\to0$ the balls used before the sum vanishes fit inside the periodic injectivity radius. The polynomial count also bounds $D_N(j)$ above by $16j^{5/4}/5+C'j$ there. This computes the distance cost in (3) itself.

**Gauge integration.** Fix $0<\lambda<1$. The pointwise native action obeys $S_g\ge8\pi^2|q|$. The [complete unweighted cell polynomial](hidden_flux_physical_log_rate.md) has norm at most $e^{CV}$. Integrating the remaining factor $e^{-\lambda S_g/g^2}$ over the full Haar domain costs at most $(C_\lambda g)^{9V-9}$ by the independent-plaquette bound. The [true vacuum](../../../../sector_normalization.md) is at least $(cg)^{9V+3}(g/N)^{60}$, also for the four-corner action by the original two-sided plaquette comparison. Their log ratio is at most $C_{K,\lambda}V$. Applying (3) before this common integral gives, for any set $A$ of charges with nonzero source,
$$
 \log\frac{Z_w(z;A)}{Z_0(g)}
 \le C_{K,\lambda}V+
 \sup_{q\in A}\left\{
   \frac{zq-(1-\lambda)8\pi^2|q|}{g^2}
       -\frac{16\mu}{5}|q|^{5/4}+C'\mu|q|\right\}.
 \tag{5}
$$
At fixed $z,\lambda,\mu$, the supremum over all integers is at most $C(1+g^{-10})$, by maximizing a linear function of $|q|$ minus a positive multiple of $|q|^{5/4}$. This proves the first limit in (1). For $|q|\ge Q_N$ the linear correction divided by $|q|^{5/4}$ tends uniformly to zero since $g^{-2}/Q_N^{1/4}\to0$. Also $V/Q_N^{5/4}\to0$. These two estimates prove (2).

For each fixed integer $k$ the [unit-strength local insertion](local_instanton_source.md) bounds its integral divided by the original vacuum from below at logarithmic speed $1/g^2$. Thus
$$
 \liminf_{N\to\infty}g^2\log\frac{Z_w(z)}{Z_0(g)}
 \ge zk-8\pi^2|k|.
$$
The same fixed localization works for each $k$. When $|z|>8\pi^2$ take the supremum over fixed $k$ of the sign of $z$ to obtain the second limit in (1). No estimate uniform in $k$ was used in this passage. Equations (1) and (2) concern sources localized in fine cells. The bounded-charge upper estimate at fixed physical source resolution remains open.
