# Independent review of the six full-mass spin bounds

Issue 149, Wilson–Majorana B08.3. Human operator Li Botao. Distinct AI review by OpenAI Codex. I checked the [full-mass result](pilot_spin_mass_cap.md) against worker source `375d6163f41b28920b69e719b300b5aaa38eb3a5` and both archived outputs. The six forward, origin-zero projections have the stated negative signs on the closed mass interval. [Task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149)

## Common field

I read the cluster plans `dec01-lags-pilot/plan.json` (six two-endpoint jobs) and `dec01-interior-pilot/plan.json` (24 single-node jobs). Both plans and the actual executable have SHA-256 `2019cd77056724e117f3e31c4faed13eccbaeed212077973b17d0e1b0554767a`. The cluster launchers have SHA-256 `dda92f7496503c7ea656c0432ba55efa8139a435c679f5dbb7d80555ffd29a22` and `9445a01076f9baa4931a3a500ef60c033cc4c6b25003311b5cfe3436a91bfeb3`, respectively. I checked these against the launcher files. Both use 32 threads on the same partition with dynamic teams disabled. At period $N$ and hot flag $h$, the seed is $30000000+100N+h$, with 48 sweeps at $4\log N$ and time origin zero.

Each direction and update color is processed in a fixed loop, with a statically partitioned site vector and one random stream per thread. Consecutive periodic coordinates have distinct colors, including at odd $N=45$, where the final coordinate has color 2 and the first has color 0. A staple reads parallel links of the updated direction only at neighboring sites. No same-color update can change those inputs during the loop. The heat bath precedes use of the trial mass and choice of observed lags. These facts give common field generation across the six jobs or evaluations at fixed $(N,h)$ under the registered cluster runtime. The row files record a common floor at all six masses. They do not contain direct hashes of the link buffers. [Heat bath](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/wilson_lattice.hpp) · [Worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp)

## Resolvent and interval arithmetic

The header floor bounds the full Hermitian part $\operatorname{Re}D_0$ of the massless Wilson matrix. The worker certifies spatial Neumann box energies, scales them by $L/(L-1)$ for box side $L$, and includes the scalar temporal half-Laplacian in each column. The squared norm difference on a temporal bond bounds the squared difference of the two site norms, including the antiperiodic seam. Averaging the $L$ offsets counts a spatial bond $L-1$ times and a temporal bond $L$ times. Hence the recorded lower bound applies to the exact normalized links. Subtract $1/2592$ from that floor to obtain $d$. At every permitted mass, $\|D_m f\|\|f\|\ge\operatorname{Re}\langle f,D_m f\rangle\ge d\|f\|^2$. Finite dimension gives $\|D_m^{-1}\|\le 1/d$, including for nonnormal $D_m$. [Certified floor](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/neumann_columns.hpp)

For $D_m=D_0+mI$, differentiating six times gives $(D_m^{-1})^{(6)}=6!D_m^{-7}$. Each clover is one half of four imaginary unit-quaternion parts and has norm at most two. A source combining electric and magnetic amplitudes $(a,b)$ contains three unit Clifford blades per group. Its spatially averaged column has norm at most $6(|a|+|b|)/\sqrt{N^3}$, and the corresponding summed sink has norm at most $6(|a|+|b|)\sqrt{N^3}$. There are two external columns per spin. Dividing by $a^2+b^2$ yields the factor $72(|a|+|b|)^2/(a^2+b^2)$ for the real scalar projection.

The six masses are equally spaced by $2/(5\cdot2592)$. In the coordinate that sends them to $0,1,\ldots,5$, the product of the six absolute distances on cell $[k,k+1]$ is bounded by $(k+1)!(5-k)!\le5!$. The real scalar interpolation remainder is therefore bounded by
$$
 \frac{72(|a|+|b|)^2}{(a^2+b^2)d^7}\,5!\left(\frac{2}{5\cdot2592}\right)^6.
$$
This derivation also checks the power of $d$ and the factorial in the exact resolvent formula.

I ran `python3 -I -B replay_pilot_spin_cap.py` and separately parsed the 36 raw records, combined both ordered cross terms with signed interval weights, and computed the Bernstein coefficients by exact rational Gaussian elimination. On each of the 32 cells I evaluated the six Lagrange polynomials at local coordinates $i/5$ and inverted the degree-five Bernstein evaluation matrix there. Maximizing each signed sum over the node boxes and taking the largest coefficient gives an upper bound on the entire cell. The table lists the lower bound on the negative projection after adding the remainder, and the outward upper bound on that remainder. Both columns use units of $10^{-12}$. [Endpoint records](ward_cap_spin_pilots.xz) · [Interior records](pilot_spin_interior.xz) · [Replay](replay_pilot_spin_cap.py)

| $N$ | $h$ | Lag | Spin | $(a,b)$ | Negative projection exceeds | Remainder below |
|---:|---:|---:|:---:|:---:|---:|---:|
| 36 | 0 | 11 | $-$ | $(5,-4)$ | 1166635 | 228 |
| 36 | 1 | 11 | $-$ | $(5,-4)$ | 1220475 | 172 |
| 45 | 0 | 15 | $-$ | $(5,-3)$ | 87645 | 128 |
| 45 | 1 | 15 | $-$ | $(5,-3)$ | 570509 | 90 |
| 48 | 0 | 15 | $+$ | $(0,1)$ | 43132 | 206 |
| 48 | 1 | 15 | $+$ | $(0,1)$ | 124588 | 143 |

## Neighborhoods and physical scope

For the open link-chord tubes of radius $2^{-48}$ I checked $d-16\cdot2^{-48}>1/22$ against each recorded floor. Gauge covariance preserves the bounds throughout each gauge orbit. The ratio $(|a|+|b|)^2/(a^2+b^2)\le2$ and the two clover variations and one resolvent variation give
$$
 2(576\cdot22+1152\cdot22^2)2^{-48}
 =\frac{4455}{1099511627776}<5000\cdot10^{-12}.
$$
The weakest signed margin is consequently greater than $(43132-5000)10^{-12}>38000\cdot10^{-12}$. At each period the direction is the same on the two tubes, so any convex mixture, also with mass-dependent weights, preserves this bound. On each tube the real Pfaffian keeps its positive orientation by invertibility throughout the cap and continuity from its positive endpoint.

At $m=1/2592$, let $p$ be the physical vacuum probability outside the union of the two tubes. The transfer square has nonnegative unrestricted mean. Its pointwise magnitude is bounded by $144/m$ from the rank-two norm estimate and $\operatorname{Re}D_m\ge mI$. The tubes have positive vacuum probability since they are open and the positive-mass density is strictly positive. Thus
$$
 0<144\cdot2592\,p-38000\cdot10^{-12}(1-p),
 \qquad p>\frac{19}{186624000000019}.
$$
The result concerns these three finite periods and their specified temporal origins. The signs of the unrestricted two-history Ward numerator and denominator, and their required regulator-uniform estimates, remain open. [Physical transfer representation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md)
