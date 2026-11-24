# Direction dependence of the signed axial Ward zero

Use the [point-split singlet axial Ward ratio](signed_singlet_axial_ward_zero.md) in the original thermal Wilson–Majorana measure at $g^2=K/\log N$, $K>0$. Keep its pseudoscalar spectator at zero. Let $R$ be the positive integer displacement in each occupied spatial direction on the same time slice. For each of the three sink positions below, there is a common sequence $L_N\to\infty$, $L_N\le\sqrt N$, such that whenever $R\to\infty$ and $R\le L_N$, a real bare zero exists. Every zero in $|m|\le1/R$ has the indicated limit.

| Spatial sink | Limit of the bare zero |
|---|---|
| $(R,0,0)$ | $R^4 m\to-72$ |
| $(R,R,0)$ | $R^6 m\to-306$ |
| $(R,R,R)$ | $R^4 m\to 8/3$ |

In particular the first and third conditions have disjoint zero sets in this interval for all sufficiently large cutoffs. The physical separation of each pair tends to zero at fixed torus side. The statement concerns the unsubtracted current in this ultraviolet window.

**Free insertion.** Denote the Wilson multiplier by $W=\sum_{\mu\;\mathrm{coordinate\ axes}}(1-\cos p_\mu)$, the free inverse by $S_m(p)=(m+W-i\gamma_\mu\sin p_\mu)/[(m+W)^2+\sum_{\mu\;\mathrm{coordinate\ axes}}\sin^2 p_\mu]$, and its Fourier coefficient by $S_m(x)$ with measure $d^4p/(2\pi)^4$ and phase $e^{ipx}$. A coordinate spin contraction here uses the Euclidean metric. In the flat vacuum the two pseudoscalar one-point traces vanish. The separated identity and the Majorana Wick contraction give the exact Ward ratio
$$
 m+\frac{\operatorname{Re}\operatorname{tr}[(W S_m)(x) S_m(x)^*]}
              {\operatorname{tr}[S_m(x) S_m(x)^*]} .
$$
The original contact is supported at zero. The fermion loop sign, color multiplicity and Majorana normalization cancel in this quotient of free contractions.

For this symbol expansion write $t=|p|^2$, $b=\sum_{\mu\;\mathrm{coordinate\ axes}}p_\mu^4$, $c=\sum_{\mu\;\mathrm{coordinate\ axes}}p_\mu^6$. The denominator at $m=0$ is $t+t^2/4-b/3+2c/45-tb/24+O(|p|^8)$. Dividing $W=t/2-b/24+c/720+O(|p|^8)$ by it gives the following nonpolynomial terms at degrees two and four:
$$
 \frac b{8t},\qquad -\frac c{48t}+\frac {b^2}{24t^2}.
$$
Thus in the $i$th vector component of $W S_0$, after the common factor $-i\gamma_i$, the terms at degrees three and five that survive at separated points are
$$
 \frac{p_i b}{8t},\qquad
 -\frac{p_i c}{48t}+\frac{p_i b^2}{24t^2}-\frac{p_i^3 b}{48t}.
$$
All other terms through degree five are polynomials and contribute only at the Fourier origin up to rapidly decaying cutoff errors. The scalar component $W^2/(W^2+\sum_\mu\sin^2p_\mu)$ has polynomial terms through degree four and is $O(|x|^{-10})$ at separated points. For each subtracted homogeneous remainder of degree $h$, its $j$th derivatives on a small shell of radius $s$ are $O(s^{h-j})$ by the analytic sine and cosine expansions and the elliptic denominator. A smooth shell contributes $C_j s^{4+h}(1+s|x|)^{-j}$. Summing with $j>4+h$ justifies the stated remainders. The complement of the origin is smooth on the momentum torus. The continuum homogeneous Fourier coefficients below may equivalently be computed with a smooth cutoff equal to one near zero: dyadic integration by parts on the complementary continuum shells gives arbitrary inverse powers of $|x|$.

For $x\ne0$, the transforms of $1/t$ and the finite part of $1/t^2$ are respectively $G(x)=1/(4\pi^2 |x|^2)$ and $H(x)=-\log|x|/(8\pi^2)$. Indeed $-\partial^2 H=G$ there, with $1/t$ fixed by the Euclidean flux normalization. Additive constants in $H$ disappear under the differentiations. In the following expressions $\partial_i$ denotes the derivative in axis $i$ and each sum over $j$ or $k$ ranges over the four momentum axes. The leading vector coefficient of $S_0$ is $-\partial_i G$. The next two separated vector coefficients of $WS_0$ are
$$
 -\frac18\partial_i\sum_j\partial_j^4G,\qquad
 -\frac1{48}\partial_i\sum_j\partial_j^6G
 -\frac1{24}\partial_i\sum_{j,k}\partial_j^4\partial_k^4H
 -\frac1{48}\partial_i^3\sum_j\partial_j^4G .
$$
The radial derivative at the three directions can be evaluated without angular conventions. Set $x=(R,\ldots,R,0,\ldots,0)$ with $n=1,2,3$ occupied spatial axes. By reflections and permutations both vectors vanish in the other directions and have identical components in the occupied ones. At $R=1$, the following entries give the first component and the individual ratios of the two displayed numerators to $-\partial_1G$:

| $n$ | $-\pi^2\partial_1G$ | Degree-three ratio | Degree-five ratio |
|---:|---:|---:|---:|
| 1 | $1/2$ | $72$ | $5328$ |
| 2 | $1/8$ | $0$ | $306$ |
| 3 | $1/18$ | $-8/3$ | $1168/27$ |

For instance $\sum_j\partial_j^4G=(384\sum_j x_j^4/|x|^4-192)/(4\pi^2 |x|^6)$. At the two-axis diagonal its entire gradient vanishes, so the degree-five term supplies the first nonzero Wilson insertion. The [rational derivative replay](verify_axial_orientation_shift.py) evaluates both columns directly by Taylor expansion of $G(x+y)$ and $H(x+y)$ at each nonzero $x$. At general $R$, the leading gluino has degree $-3$ with remainder $O(R^{-5})$ in its vector part, and the two Wilson vectors have degrees $-7$ and $-9$ with remainder $O(R^{-11})$. The gluino scalar is $O(R^{-6})$ by the same division. It follows that at $m=0$ the three flat ratios are $72/R^4+O(R^{-6})$, $306/R^6+O(R^{-8})$, and $-8/(3R^4)+O(R^{-6})$, in that order.

**Locating all bare zeros.** On $|m|\le1/R$ the uniform massive propagator limit in the [singlet calculation](signed_singlet_axial_ward_zero.md) gives $\|S_m(x)\|\ge c R^{-3}$ on each of the three rays. The Hilbert–Schmidt norm is used. The vector radial derivative of the massive scalar Green function is strictly negative at the three separated radii. Its absolute value has a positive minimum on the compact rescaled mass interval. Also $\partial_m S_m=-S_m^2$. On shells $|p|\ge1/R$ the differentiated symbol is of order $-2$ uniformly in $m$, while $W\partial_m S_m$ is of order zero. In the inner ball the sine part gives the integrable bounds $C/|p|^2$ and $C$, respectively. Summing the outer shells by parts gives
$$
 \|\partial_m S_m(x)\|\le C R^{-2},\qquad
 \|\partial_m(WS_m)(x)\|\le C R^{-4}.
$$
Consequently the mass derivative of the free Wilson-insertion quotient has modulus at most $C/R$: in differentiating the denominator one uses $\|(WS_m)(x)\|\le C(R^{-7}+|m|R^{-4})$ and the lower bound above. Hence the full free Ward ratio equals $m$ plus its value at $m=0$, with error $O(|m|/R)$ on that entire interval.

Use the fixed-offset, compact-mass comparison of the [original signed current](signed_singlet_axial_ward_zero.md) for the three rays at once. Take the error in each full correlator at $R\le j$ to be at most $e^{-j}$ after the common threshold $N_j\ge j^2$. For $L_N=\max\{j:N_j\le N\}$, the error of the quotient is smaller than any fixed inverse power of $R$ on the stated sequences, since its denominator has modulus at least $cR^{-6}$. Opposite signs at $m=\pm1/R$ give a zero by finite-cutoff continuity. Every zero in that interval satisfies the preceding expansion. Absorbing $C|m|/R$ first bounds $m$ by the leading zero-mass term in magnitude and then gives each limit in the table.
