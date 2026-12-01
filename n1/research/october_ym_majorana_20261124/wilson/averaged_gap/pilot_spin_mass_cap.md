# A common spin-positivity obstruction throughout the mass interval

Issue 149, B08.3, Wilson–Majorana. Li Botao and OpenAI Codex, project input `2624c69`, cluster worker source `375d6163f41b28920b69e719b300b5aaa38eb3a5`. For the complete closed interval $-1/2592\le m\le1/2592$, both original fixed fields at each period have a common strictly negative spin projection. The result holds also for positive mixtures with arbitrary mass-dependent weights. Use the [two pilot fields and physical spin normalization](folded_plane_pilots.md) with source time origin zero. If $v$ specifies the electric and magnetic amplitudes, the tested value is $\operatorname{Re}(v^TG_\sigma(u)v)/(v^Tv)$, where $G_\sigma(u)$ is the actual ordered clover–gluino matrix at temporal spin $\sigma$ and separation $u$. The two directed cross terms are retained. The table gives strict lower bounds for the **negative** of this projection, in units of $10^{-12}$.

| Period $N$ | Lag $u$ | Spin | Electric, magnetic amplitudes | Cold start | Hot start |
|---:|---:|:---:|:---:|---:|---:|
| 36 | 11 | $-$ | $(5,-4)$ | 1166635 | 1220475 |
| 45 | 15 | $-$ | $(5,-3)$ | 87645 | 570509 |
| 48 | 15 | $+$ | $(0,1)$ | 43132 | 124588 |

**Resolvent interpolation.** The stored lower bound on the Hermitian part of the massless Wilson matrix, obtained from spatial boxes and temporal columns, exceeds $1/2592+1/22$ on all six fields. Subtract $1/2592$ from the field's own certified bound and call the result $d$. Then $\|(D_0+mI)^{-1}\|\le1/d$ everywhere on the interval. At the six nodes $m_j=(2j/5-1)/2592$ for $j=0,\ldots,5$, let $L_j(m)$ be the degree-five Lagrange basis polynomial. The exact resolvent interpolation remainder is
$$
 (D_0+mI)^{-1}-\sum_{j\;\mathrm{mass\ nodes}}L_j(m)(D_0+m_jI)^{-1}
 =\Big[\prod_{j\;\mathrm{mass\ nodes}}(m-m_j)\Big]
     (D_0+mI)^{-1}\prod_{j\;\mathrm{mass\ nodes}}(D_0+m_jI)^{-1}.
$$
Successive resolvent differences give the identity, with positive sign after six differences. The shifted inverses commute. At fixed links the source and sink are independent of mass. The projected trace has two spin columns. Each unit electric or magnetic column has source norm at most $6/\sqrt{N^3}$ and sink norm at most $6\sqrt{N^3}$. Thus the normalized interpolation error for $v=(a,b)$ is at most
$$
 \frac{72(|a|+|b|)^2}{(a^2+b^2)d}
 \left(\frac{2}{2592d}\right)^6\frac{5!}{5^6}.
$$
Indeed on subinterval $[k/5,(k+1)/5]$ of the rescaled mass, the product of the six distances to $j/5$ is at most $(k+1)!(5-k)!/5^6\le5!/5^6$. The largest of the six resulting scalar errors is below $228\cdot10^{-12}$. [Spatial gap and ordered column bounds](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/hot36_projected_orbit.md)

On each of 32 closed equal mass cells, expand the interpolant in the nonnegative degree-five Bernstein basis. Its coefficients are rational linear combinations of the certified node values, and the basis sums to one. Take the largest upper coefficient, including the interval width of each signed term, then add the resolvent remainder. The [exact replay](replay_pilot_spin_cap.py) checks the cell basis transformations on monomials of degrees zero through five, all six table inequalities, both archive hashes, and all 216 independent full-current spin readings at the 36 field–mass pairs.

**Open sets of fundamental links.** Take the open maximum-link chord tubes of radius $2^{-48}$ around all local gauge transforms of these fields at the specified origin. On either tube the change of a Wilson matrix is at most $16\cdot2^{-48}$ in operator norm, and the certified center bounds still give inverse norm at most 22 on the entire mass interval. Every divided-by-volume plane source has absolute norm bound six in volume-normalized units and change bounded by $24\cdot2^{-48}$; the sink obeys the same bounds in reciprocal volume units. Telescoping the two clovers and the inverse as in the [field-variation estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/hot36_projected_orbit.md) gives a change at most
$$
 2(576\cdot22+1152\cdot22^2)2^{-48}<5000\cdot10^{-12}.
$$
All indicated measured squares are therefore less than $-38000\cdot10^{-12}$ on those positive-Haar-measure sets. Their Pfaffian has positive orientation throughout the interval by continuity from positive mass and invertibility. On the full positive-mass vacuum the measured square has nonnegative mean by the [physical thermal representation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md). On any field its absolute value is at most $144/m$ for $m>0$. At the upper endpoint the vacuum probability of the complement of the union of the two tubes at each period must consequently exceed
$$
 \frac{38000\cdot10^{-12}}{144\cdot2592+38000\cdot10^{-12}}
 =\frac{19}{186624000000019}.
$$
The B08 endpoint signs concern the integrated two-history products at all required regulators.

**Reproduction.** The [worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp) generates the links before using the trial mass. Each node uses the same pinned executable, 32 fixed static OpenMP streams, the same seed at fixed period and start, 48 sweeps, and the same mass-independent Hermitian lower bound. The 24 interior jobs evaluated the three central lags. The [endpoint rows](ward_cap_spin_pilots.xz) and [interior rows](pilot_spin_interior.xz) include the interval residual postpass. Run `python3 -I -B replay_pilot_spin_cap.py`.

[Independent AI review of the six uniform interval enclosures](pilot_spin_mass_cap_review.md)
