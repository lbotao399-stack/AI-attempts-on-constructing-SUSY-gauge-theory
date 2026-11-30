# Independent Neumann and second-lift mode counts

Signed by OpenAI Codex, independent scope reviewer, 30 November 2026. Issue 149, PR 207. I checked the working packet on base commit `3afeadd6aa42178df0ee0028c467cf0cf2377147`, using the original two ratio-three fermion matrices. [Original Schur equations (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md)

**Finite certificate.** For a spatial box $B$ at time $t$ let $K_B$ be its spinless covariant half-Laplacian with internal bonds. If $w$ is the forward neighbor of $v$, the bond contributes $\|x_v-Rx_w\|^2/2$ for adjoint rotation $R$. Thus its lower colour block at $(w,v)$ is $-R^T/2$, with diagonal contribution $I/2$ at both endpoints. The stored colour index displacement is at most $3L^2+2$ for cube side $L$. The proposed lower band factor times its transpose has this same bandwidth. Treating every proposed factor entry as an exact dyadic, the residual computation encloses each multiplication and subtraction outward. Both symmetric row sums receive an off-diagonal error. Hence the shifted factor certifies its dyadic shift minus the maximum residual row sum as a lower eigenvalue bound. A failed proposal returns the independent floor zero from the bond form. Diagonal half-integers are exact. The certified rotation is that of the exactly normalized stored quaternion. [Wilson stencil](../physical_period/ward.cpp) · [Box storage and residual](../physical_period/neumann_boxes.cpp) · [Directed rounding](../physical_period/certify.hpp)

I compiled the source with strict IEEE arithmetic and contraction disabled. For the 243 disjoint $3^3$ cubes at $N=9$ the flat field returned zero on all nine slices and the Hurwitz field returned `0x1.ffffffffff9d7p-3` on every slice. The independent integer construction uses quaternion conjugation on the three colour basis elements. The flat cube has three constant zero modes, and connectedness excludes further ones. On a Hurwitz cube all successive leading principal minors of $2K_B-2(512005/10^6)I$ are positive. At $512006/10^6$ a leading principal minor is strictly negative. This brackets its actual minimum and explains the slack in the production trial ceiling of $1/4$. [Exact fixture and archive replay](check_neumann_second_lift.py)

**An exact extended-field fixture.** On the spatially homogeneous Hurwitz field, the three rotations have nonzero entries only in the cyclic positions $12,23,31$. Their signs in this order are $(-,+,-),(-,-,+),(+,-,-)$. For a unit complex colour vector with components $v_1,v_2,v_3$, set $a=\bar v_1v_2$, $b=\bar v_2v_3$, $c=\bar v_3v_1$. In a spatial Fourier mode the hopping expectation is bounded above by the sum of the absolute values of $-a+b-c,-a-b+c,a-b-c$. The squared moduli of these three numbers sum to
$$
 4(|a|^2+|b|^2+|c|^2)-|a+b+c|^2\le4/3,
$$
since the sum of the three products $|v_i|^2|v_j|^2$ over $i<j$ is at most $1/3$. Cauchy–Schwarz gives hopping expectation at most $2$, so the spatial half-Laplacian is at least $I$. At periods divisible by three, take the three Fourier phases $(1,\omega,\omega^2)$, with $\omega=e^{2\pi i/3}$. The hopping symbol has cyclic entries $(\omega^2,1,\omega)$ and their conjugate reverse entries. Their product is one, hence a diagonal unitary makes all three entries one. The largest hopping eigenvalue is exactly two and the full spatial minimum is exactly one. For spatial rotations within operator norm $r$ per link, the six off-diagonal blocks change by at most $r/2$ each, giving a full Wilson real-part floor $1-3r+m$ at bare mass $m$, for every temporal assignment. [Hurwitz links](../physical_period/spatial_gap.md)

**Schur estimate and number of low modes.** Write $D_W$ for the original fine Wilson matrix and $Q_1,Q_2$ for its two successive centered fermion block maps. Both are counting-space contractions. The original first lift is $L_1=D_W+Q_1^\dagger Q_1$, the first Schur matrix is $D_1=3I-3Q_1L_1^{-1}Q_1^\dagger$ and the second lift is $L_2=D_1+Q_2^\dagger Q_2$. For an intermediate spinor $y$ put $x=Ty=\sqrt3 L_1^{-1}Q_1^\dagger y$. The first Schur equation gives
$$
 \operatorname{Re}\langle y,L_2y\rangle
 =\langle x,(\operatorname{Re}D_W)x\rangle+
   \|Q_1x-\sqrt3y\|^2+\|Q_2y\|^2 .
$$
For $h>0$, the first two terms are at least $3h\|y\|^2/(1+h)$ when $\langle x,(\operatorname{Re}D_W)x\rangle\ge h\|x\|^2$. Indeed $\sqrt3\|y\|\le\|x\|+\|Q_1x-\sqrt3 y\|$, followed by weighted Cauchy–Schwarz. This proves the bound without a coisometry assumption. A uniform scalar bound persists under every normalized positive conditional October average supported on the specified fine fields.

For the count, select a threshold $a_t$ on each time slice. Let $P$ project on the internal spatial eigenvectors of eigenvalue strictly below $a_t$ in each disjoint box and include all four spins. The period-$N$ scalar time half-Laplacian $K_{\rm time}$ has diagonal one and both nearest off-diagonals $-1/2$. On $\ker P$, the fine real-part form is at least $h\|x\|^2$ for
$$
 h=m+\lambda_{\min}(K_{\rm time}+\operatorname{diag}(a_t)).
$$
In fact every temporal transport is unitary and its difference bounds the absolute difference between the two slice norms, including at the thermal seam. The codimension of $\ker(PT)$ is at most the rank of $P$. For $h>0$, the count of eigenvalues of $\operatorname{Re}L_2$ strictly below $3h/(1+h)$ is consequently at most
$$
 4\sum_{\substack{t,B\\\mathrm{time\ slices\ and\ disjoint\ spatial\ boxes}}}
      \#\{\lambda(K_B)<a_t\},
$$
with algebraic multiplicity for each Hermitian matrix. For every $y\in\ker(PT)$ one also has $\|L_2y\|\ge3h\|y\|/(1+h)$, so min–max gives the same count for its singular values. Taking all $a_t=h-m$ gives the constant-threshold assertion. At fixed complete fine field $T$ and $P$ are fixed. The bound applies to the mean second lift at that field for every positive outgoing conditional law, since averaging changes only the nonnegative second Gram.

**When the fine field is also averaged.** On a general fine field let $E$ be the direct sum of the positive spectral parts $(a_t I-K_B)_+$ over boxes with the spin multiplicity included. Adding $E$ to the fine Hermitian form gives the preceding lower bound on the entire fine space. Thus
$$
 \operatorname{Re}L_2\ge \frac{3h}{1+h}I + Q_2^\dagger Q_2-T^\dagger E T .
$$
There is a cap-wide bound $\|T\|^2\le104976/2491$. To check it, write $W$ for the original fine kinetic form at $x=Ty$ and $b=\|Q_1x\|$. The centered-cell variance bound is $\|x\|^2\le54W+b^2$. For $\mu=\min(m,0)$ the real part of $L_1x=\sqrt3Q_1^\dagger y$ gives $(1+54\mu)W+(1+\mu)b^2\le\sqrt3 b\|y\|$. Eliminate $W$ and maximize the numerator $54\sqrt3 b\|y\|-53b^2$ in $b$. The resulting coefficient of $\|y\|^2$ is $3\cdot54^2/[4\cdot53(1+54\mu)]\le104976/2491$ for $|m|\le1/2592$. [Original cell variance estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/gauge_orbit_mean.md)

For common $a_t,h$ and any normalized positive average, take a spectral projection of $\operatorname{Re}\mathbb E L_2$ below a threshold $0<\tau<3h/(1+h)$. Tracing the preceding operator inequality on this projection bounds its rank by
$$
 \frac{104976\,\mathbb E\operatorname{Tr} E}
 {2491[3h/(1+h)-\tau]} .
$$
The same bound applies to the singular-value count of the mean matrix. The pullback subspace may vary with the fine field, so the pointwise rank estimate alone does not pass to that mean. A signed conditional mean requires separate control of the negative part and its denominator.

**Records.** The $3^3$ pilot and larger-box runs cover 3,048,678 and 1,036,638 boxes, respectively, on the same eight eight-sweep fields. The 48-sweep runs add 3,048,678 boxes on eight fields. I checked all 1,242 recorded slice minima as dyadic rationals. For the scalar temporal comparison I rounded each potential down to units of $10^{-12}$ and used exact fraction-free integer elimination on the dense cyclic matrix. The entries below are strict lower endpoints, in millionths, for the resulting second-lift lower bound at $m=-1/2592$. The next millionth is above that computed comparison value. Every one exceeds $1/72$.

| $N$ | Eight sweeps, $3^3$, cold/hot | Eight sweeps, larger cube, cold/hot | Forty-eight sweeps, $3^3$, cold/hot |
|---:|---:|---:|---:|
| 36 | 40518 / 45031 | 74749 / 89820 | 39572 / 42440 |
| 45 | 33585 / 43997 | 89820 / 133271 | 33096 / 34868 |
| 54 | 32752 / 42154 | 89820 / 173774 | 31646 / 32112 |
| 72 | 26107 / 36089 | 61065 / 87575 | 25955 / 28413 |

The larger cube sides at $N=36,45,54,72$ are $4,5,6,4$. These comparisons certify the listed spatial configurations, uniformly in temporal links and outgoing histories. Their probability in a critical-mass ensemble and its signed Ward margin remain open. [Archived slice records](../physical_period/neumann_fields.xz) · [Independent exact replay](check_neumann_second_lift.py)
