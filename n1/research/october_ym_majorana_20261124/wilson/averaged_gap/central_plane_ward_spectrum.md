# The central plane weights required by a nonpositive Ward endpoint

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on `113e0a622d0980eb6483289a76f04b61f074ad02`. Take the **unrestricted** thermal Wilson–Majorana integral with its original mass and plane sources, spatially averaged source and summed sink. At $t=N/3$ put $p_\sigma=p_\sigma(t)$, the signed-vacuum-normalized full square in temporal spin $\sigma=\pm1$, and let $r_\sigma=-\partial p_\sigma(t)/p_\sigma$ be the centered decay of that square. At the positive endpoint the two selected central diagonals are $L_+=G_{+,EE}(t)$ and $L_-=G_{-,BB}(t)$. At $m=1/2592$, $g^2=4/\beta=K_0/\log N$ with fixed $K_0>0$, every sufficiently large $3\mid N$ for which the physical numerator $P$ or the fitting determinant $\widehat\delta$ is nonpositive must obey
$$
 \max_{\sigma=\pm1}\frac{L_\sigma}{p_\sigma}
 \ge \frac14-C_m\,\ell^{-1},\qquad
 \ell=\lfloor\beta^p\rfloor,\quad 0<p<1/144 .                            \tag{1}
$$

**Finite-cutoff inequality.** Use the [physical reflected Gram columns][transfer] at a cut for which all the lags $t-2,\ldots,t+2$ are separated. In each spin the real electric and magnetic source combinations are vectors in the transfer-transition Hilbert space at $t$. Its spectral weights are positive in the unrestricted law. The real signed transition frequency $E$ has both thermal orientations. Shifting the cut by $j$ inserts the positive multiplier $e^{-jE}$ in every pairing. In particular, for the full vector $F$, its norm squared is $p_\sigma$ and the probability $d\pi_\sigma$ given by its spectral weights divided by $p_\sigma$ satisfies
$$
 r_\sigma=\int\sinh E\,d\pi_\sigma,\qquad
 k_\sigma^2=\frac{\int\sinh^2 E\,d\pi_\sigma}{r_\sigma^2}
 =\frac{p_\sigma(t-2)-2p_\sigma(t)+p_\sigma(t+2)}
             {4p_\sigma r_\sigma^2}.
$$
Here $p_\sigma,r_\sigma>0$ are required for the finite test. If $z_\sigma=-\partial h_\sigma(t)$ with $h_\sigma$ the real electric–full entry, its target vector is $(\sinh E)F$ in this same space. The magnetic–full entry is $p_\sigma-h_\sigma$. Cauchy–Schwarz at this single cut gives
$$
 \left|\frac{z_+}{p_+r_+}\right|\le k_+\sqrt{\frac{L_+}{p_+}},\qquad
 \left|\frac{z_-}{p_-r_-}-1\right|\le k_-\sqrt{\frac{L_-}{p_-}} .
$$
In [the original two-history products](ward_polarization_projection.md), positivity of $P$ follows if the sum of these two right sides is less than one. Positivity of $\widehat\delta$ follows if the same sum, with the plus term multiplied by $r_+/r_-$, is less than one. Indeed $P/(2Z_N^2p_+p_-r_+r_-)$ equals $z_-/(p_-r_-)-z_+/(p_+r_+)$, and $\widehat\delta/(2Z_N^2p_+p_-r_-)$ equals $z_-/(p_-r_-)+(r_+/r_-)z_+/(p_+r_+)$. Here $Z_N$ is the original thermal vacuum. Thus either nonpositive sign forces
$$
 \max_{\sigma=\pm1}\frac{L_\sigma}{p_\sigma}\ge
 \left[k_-+k_+\max(1,r_+/r_-)\right]^{-2}.                              \tag{2}
$$
The twelve inputs are the five full squares in each spin and two central plane squares.

**Concentration in the interacting measure at the required cut.** Put $M=\log(2593/2592)$ and $R=\lfloor N/7\rfloor$. The [interacting Gram lower bound (4)](positive_mass_ribbon_window.md) gives $p_\sigma(t)\ge c_m g^2\ell^{-6} e^{-Mt}160^{-(t-\ell)/\ell}$. At both $t\pm R$ the original massive two-sheet inverse and the physical clover-square bound give $p_\sigma(t\pm R)\le C_mg^2 e^{-M(t\pm R)}$. Both lags are separated and precede the midpoint. Multiplying those two ratios to $p_\sigma(t)$ by their respective compensating exponentials gives
$$
 \int e^{R|E-M|}\,d\pi_\sigma
 \le e^{RM}\frac{p_\sigma(t+R)}{p_\sigma(t)}
       +e^{-RM}\frac{p_\sigma(t-R)}{p_\sigma(t)}
 \le C_m\ell^6 160^{(t-\ell)/\ell}.
$$
For $|E-M|>48/\ell$, multiply this bound by $e^{-48(R-2)/\ell}$ to bound the integral of $e^{2|E-M|}$ on that event. The result is at most $C_m e^{-cN/\ell}$ since $48/7>(\log 160)/3$. On the complement $|\sinh E-\sinh M|\le(48/\ell)\cosh(M+48/\ell)$. Thus $\int|\sinh E-\sinh M|^2\,d\pi_\sigma\le C_m/\ell^2$. In the original unrestricted interacting measure at $t=N/3$ this yields
$$
 r_\sigma=\sinh M+O_m(\ell^{-1}),\qquad
 1\le k_\sigma^2=1+\frac{\operatorname{Var}_{\pi_\sigma}(\sinh E)}
                              {r_\sigma^2}\le1+C_m\ell^{-2}.
$$
Substitution into (2) proves (1). The actual values of the two central fractions are needed to decide the sign.

**Checks on archived gauge data.** The [period-15 archive][data15] is one hot field at one origin, with all 15 lags. In the physical transfer measure $p_\sigma(t-2)-2p_\sigma(t)+p_\sigma(t+2)=4\|(\sinh E)F\|^2\ge0$. At $t=5$ the stored intervals give the following outward enclosures for $10^6$ times that difference:

| Temporal spin | Certified range |
|---|---|
| $+$ | $[-349.271,-348.975]$ |
| $-$ | $[-1432.336,-1432.051]$ |

The [period-36 archive][data36] averages all 36 temporal origins of one hot field and records just $t-1,t,t+1$. Every physical full square satisfies $p_\sigma(t)^2\le p_\sigma(t-1)p_\sigma(t+1)$ by Cauchy–Schwarz on $e^{E/2}F,e^{-E/2}F$. All three archived plus-spin full readings are positive, yet their outward enclosures give
$$
 10^{12}\big[p_+(12)^2-p_+(11)p_+(13)\big]>14.526,\qquad
 61^2p_+(12)^2>139^2p_+(11)p_+(13).
$$
Consequently any physical log-convex triple must differ from at least one of these readings by more than $39/100$ of that reading. A positive common amplitude times $e^{-\Delta s}$ leaves the three-point ratio invariant for any $\Delta$. The archive checks sum the four original ordered plane entries before forming the square and average temporal origins before taking products. Both archives concern fixed gauge-field laws. The [exact rational replay](check_central_plane_archives.py) takes the directory containing the two pinned archives as its argument.

[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[data15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/hot15_all_planes.xz
[data36]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/hot36_plane_orbit.xz
