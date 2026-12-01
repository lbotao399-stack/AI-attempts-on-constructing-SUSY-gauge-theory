# Independent replay of the six fixed-field pilots

Issue 149, Wilson–Majorana B08. OpenAI Codex independently checked the [folded-plane calculation](folded_plane_pilots.md) for Li Botao at project input `d06905f5f587f6615a4b366ca3eb1309f41828cd`. All nine files in the worker source bundle match commit `375d6163f41b28920b69e719b300b5aaa38eb3a5` byte for byte. The six-job receipt matches the SHA-256 `266f07a6aad7bbfaf98ff53925d6bf41daa9556478548cc5bab9f0e26a679642` of the [archive](ward_cap_spin_pilots.xz). Its headers give 48 sweeps at time origin zero, hot-start label $h\in\{0,1\}$ and seed $30000000+100N+h$; the worker uses $\beta=4\log N$. Each stored mass interval contains exactly the assigned cap endpoint $\pm1/2592$ and the lower kinetic bound exceeds the modulus of both endpoints. Field identification uses the generator parameters recorded in the stream. [Worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp)

I parsed the hexadecimal dyadics as integer fractions. The $1152+1440+1536=4128$ complex boxes exhaust all lags, both spins and four ordered plane entries at each mass and start. Every imaginary interval contains zero. The [interval worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/certify.hpp) adds its inverse-bound times residual error to each source column before summing the spin trace. Independent linear recombination of the real boxes at $t=N/3$ and its two neighbors intersects all 72 directly certified complete-current readouts. These are interval-intersection checks.

For a real direction $(a,b)$ the unnormalized quadratic numerator uses $a^2\operatorname{Re}G_{EE}+ab\operatorname{Re}(G_{EB}+G_{BE})+b^2\operatorname{Re}G_{BB}$. For each coefficient of either sign I used the endpoint giving its upper bound. The two off-diagonal entries are separately supplied. A measured offset $k$ from $t$ pairs with offset $t-k$ in the opposite spin, since $N-(t+k)=t+(t-k)$. Below are floors of minus $10^{12}$ times the upper bound after division by $2(a^2+b^2)$ for the two-cut sum. The columns order the mass signs and starts explicitly.

| $N$ | Cuts | Direction | $-$ cold | $-$ hot | $+$ cold | $+$ hot |
|---:|---|---|---:|---:|---:|---:|
| 36 | 12, 24 | $(1,0)$ | 2499478 | 2472629 | 2480344 | 2449196 |
| 45 | 15, 30 | $(1,-5)$ | 40208 | 4178 | 39906 | 4244 |
| 48 | 15, 33 | $(5,-1)$ | 150360 | 169041 | 148062 | 168349 |

The first cut uses spin $-$ in every row. Comparison of the unrounded rational bounds is strict at each displayed integer. Linearity gives the same common negative margin for every convex cold/hot mixture at the specified period and mass. In the unrestricted thermal trace these projected readings are nonnegative at both cuts. Consequently the distance in this normalized reading from any pilot mixture to the physical trace exceeds the common margin. [Thermal moments](ward_reflected_moment_bounds.md)

**The ten original readings.** Write $w\in[0,1]$ for the hot weight. To pass the [physical endpoint sign criterion](running_endpoint_spin_test.md), its nonnegative readings and $r_\sigma>0$ must satisfy
$$
 4\sqrt{p_\sigma(t-1)L_\sigma(t-1)}\le p_\sigma(t-1)-p_\sigma(t+1)
 \le p_\sigma(t-1),\qquad 16L_\sigma(t-1)\le p_\sigma(t-1).
$$
Here $L_\sigma$ is the criterion's selected diagonal. I checked each of the following linear inequalities at both endpoints of the indicated $w$ interval using outward rational bounds. Affine interpolation covers the entire interval.

| $N$ | Mass sign | Verified inequalities for the actual origin-zero pilot readings |
|---:|:---:|---|
| 36 | $-$ | $16G_{+,BB}(t-1)-p_+(t-1)>10^{-6}$ for every $w$. |
| 36 | $+$ | $p_-(t)<-5\cdot10^{-7}$ for $w\le1/5$. For $w\ge1/5$, $16G_{+,EE}(t-1)-p_+(t-1)>3\cdot10^{-6}$. |
| 45 | both | $p_+(t)<-10^{-8}$ for $w\le1/100$ and $p_-(t)<-10^{-8}$ for $w\ge1/100$. |
| 48 | both | $p_-(t-1)+p_-(t+1)-2p_-(t)<-8\cdot10^{-7}$ for every $w$. |
| 48 | $-$ | $G_{+,BB}(t-1)<-4\cdot10^{-8}$ for every $w$. |
| 48 | $+$ | $16G_{+,EE}(t-1)-p_+(t-1)>10^{-6}$ for every $w$. |

At $N=45$ positivity of the two central full squares fails. At $N=48$ the displayed second difference must be nonnegative for any physical thermal moment measure, since it integrates $x^{t-4}(x-1)^2$ at base gap three. These pilot mixtures cannot even match all six physical full-square readings. At $N=36$ every mixture fails the sufficient ten-reading sign test. Failure of that test supplies no sign for the original fitted quotient. The restrictions concern the six specified fixed fields at the cap masses and origin zero. [Rational replay](check_folded_plane_pilots.py)
