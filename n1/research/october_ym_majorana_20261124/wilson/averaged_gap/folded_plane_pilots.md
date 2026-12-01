# A reflection-positivity obstruction for the paired fixed-field pilots

Issue 149, Wilson–Majorana B08. Li Botao and OpenAI Codex. At $m=\pm1/2592$ and periods $N=36,45,48$, each pair of origin-zero fields admits a common real source direction whose measured square is strictly negative even after averaging the forward and reverse thermal cuts. The same bounds hold for every positive mixture of the two pilot fields.

For a real electric–magnetic direction $v$, use the quadratic form of the ordered entries $G_{\sigma,EE},G_{\sigma,EB},G_{\sigma,BE},G_{\sigma,BB}$ at lag $u$ in temporal spin $\sigma$. The normalized test is
$$
 \frac{\operatorname{Re}\big[v^T G_{\sigma}(u)v+
                 v^T G_{-\sigma}(N-u)v\big]}{2\,v^Tv}.
$$
In the [original reflected thermal representation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md) both terms are nonnegative squared norms at these separated lags. For each single-origin field the interval checker evaluates both real ordered cross terms independently. At $t=N/3$ it gives the following strict upper bounds simultaneously at both masses and on both fields.

| $N$ | $u$ | $\sigma$ | $v$ in electric, magnetic order | Upper bound on $10^{12}$ times the test |
|---:|---:|---:|---|---:|
| 36 | $t$ | $-$ | $(1,0)$ | $-2449196$ |
| 45 | $t$ | $-$ | $(1,-5)$ | $-4178$ |
| 48 | $t-1$ | $-$ | $(5,-1)$ | $-148062$ |

Linearity preserves each bound under every convex mixture, including a different weight at each mass. Consequently a physical nonnegative result requires an absolute change in the normalized test larger than the magnitude in the last column times $10^{-12}$.

**Ten physical readings.** In the [endpoint sign test](running_endpoint_spin_test.md) write $p_\sigma$ for the full square in spin $\sigma$ and $L_\sigma$ for the selected plane square. At lag $t-1$ the test requires $16L_\sigma(t-1)\le p_\sigma(t-1)$. Indeed four times the square root of $p_\sigma(t-1)L_\sigma(t-1)$ is bounded by $p_\sigma(t-1)-p_\sigma(t+1)$, which is at most $p_\sigma(t-1)$ when the physical inputs are nonnegative. For a convex mixture let $w$ be the hot weight. The following inequalities hold throughout the indicated closed intervals by affine interpolation. $E_+$ and $B_+$ in the table denote the plus-spin electric and magnetic squares.

| $N$ | Mass sign | Hot weight | Certified inequality |
|---:|:---:|---|---|
| 36 | $-$ | all | $16 B_+(t-1)-p_+(t-1)>10^{-6}$ |
| 36 | $+$ | $w\le1/5$ | $p_-(t)<-5/10^7$ |
| 36 | $+$ | $w\ge1/5$ | $16 E_+(t-1)-p_+(t-1)>3/10^6$ |
| 45 | both | $w\le1/100$ | $p_+(t)<-10^{-8}$ |
| 45 | both | $w\ge1/100$ | $p_-(t)<-10^{-8}$ |
| 48 | both | all | $p_-(t-1)+p_-(t+1)-2p_-(t)<-8/10^7$ |
| 48 | $-$ | all | $B_+(t-1)<-4/10^8$ |
| 48 | $+$ | all | $16E_+(t-1)-p_+(t-1)>10^{-6}$ |

At period 48 the three full readings also violate convexity of the physical full square, a positive sum of transfer exponentials. At all three periods every mixture fails the sufficient ten-reading certificate at both masses. The sign of a fitted ratio cannot be inferred from failure of a sufficient test.

**Reproduction.** The [C++ worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp) used cold and hot starts labeled by $h=0,1$, seed $30000000+100N+h$, 48 sweeps at $\beta=4\log N$, origin zero, and all $N$ time lags. The cover sides were $4,5,4$ at the three respective periods. The signed exact masses lie inside the stored binary intervals. The [archived rows](ward_cap_spin_pilots.xz) contain $8\cdot2\cdot2(36+45+48)=4128$ certified plane entries. Reconstructing the complete three-channel currents at the center and its two neighbors intersects all 72 independently computed spin readouts. Run `python3 -I -B check_folded_plane_pilots.py`. The two fields per period have fixed links after sampling. The physical gauge and fermion integration remains open. [Rational replay](check_folded_plane_pilots.py)

[Independent AI replay and scope review](folded_plane_pilots_review.md)
