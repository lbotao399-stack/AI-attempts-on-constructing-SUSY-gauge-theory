# Dependence of the finite Ward mass fit on hot and cold starts

At $6^4$, temporal separation two and Wilson stiffness $\beta=8$, two hot and two cold chains ran 2,048 steps at each of the three deeper central masses. The four original source sites are $0,21,111,126$. Each reported sign below is computed over the exact decimal batch sums stored by the solver. The calculation retains both ordered choices of distinct seeds within each initialization. It tests the finite-chain estimator; establishing its stationary expectation or its continuum limit requires further input.

For each probe, the two measured spin projections of the mass, mixing and divergence channels are denoted by $\chi,T,S$, in the order of the [measurement code](cross_chain_ward.py). The ordered denominator and numerator use the $\chi,S$ entries from the first chain and $T$ from the second. They are
$$
\chi_0 T_1-\chi_1 T_0,\qquad S_1 T_0-S_0 T_1.
$$
Give the hot starts weight $w\in[0,1]$. The cold–cold stratum receives total weight $(1-w)^2$, each of the two mixed initialization strata receives total weight $w(1-w)$, and the hot–hot stratum receives total weight $w^2$. Within each stratum divide by its number of ordered distinct-seed pairs. Both determinants are therefore quadratic in $w$. The [exact replay](initialization_scan.py) isolates every real root in the closed unit interval. It also checks the sign of the difference between the magnetic and electric ratios by multiplying through by the squares of their two denominators.

| Central mass | Negative retained states, steps 1–2,048 | Full denominator, steps 1,025–2,048 | Full numerator, steps 1,025–2,048 |
|---|---:|---|---|
| $-5/8$ | $0/8192$ | negative for all $w$ | negative for all $w$ |
| $-3/4$ | $121/8192$ | negative for all $w$ | negative for all $w$ |
| $-7/8$ | $219/8192$ | negative for all $w$ | positive at $w=0$, negative at $w=1$ |

The full numerator at $-7/8$ has exactly one root in $[0,1]$ in that window. It is simple and lies strictly between $1148/1531$ and $1151/1535$. In the same window the magnetic mass minus the electric mass is negative for every $w$ at all three centers. Both individual denominators are nonzero throughout. The earlier window gives a different result at $-7/8$: the numerator is positive throughout, and the denominator has one simple root between $76/87$ and $843/965$. The sign bracket for the physical mass remains unresolved. [12-chain raw checkpoint](ward-a8-extended-2048.rows.gz) · [Exact rational root intervals and Pfaffian counts by seed](initialization-2048.json)

In the primary scan all 64 chains completed 4,096 steps. The eight center/temperature combinations together have 262,144 retained base states, all with positive Pfaffian. On steps 2,049–4,096, the equal-initialization distinct-chain full denominator and numerator are negative at every center, including every single-chain deletion. [64-chain raw checkpoint](ward-a8-four-origin-4096.rows.gz) · [Primary validation and sign counts](analyze_mass_scan.py) · [Cross-chain determinants](cross_chain_ward.py)

The 64 primary chains subsequently recorded zero negative base Pfaffians in 327,680 retained steps. In the 2,561–5,120 window the pooled full numerator and denominator remained negative at all eight centers after every single-seed deletion. The 12 deeper chains recorded 340 negative base states in 27,648 steps. On steps 1,153–2,304 the full denominator stayed negative for all hot weights at all three centers. At $-7/8$ the full numerator is positive for cold weight one, negative for hot weight one, and has one simple hot-weight root strictly between $456/607$ and $151/201$. At $-3/4$ and $-5/8$ the full numerator is negative for every weight. All 3,072 deeper states added after step 2,048 have positive base sign. These intervals enclose roots in the finite-chain initialization weight. [Rational result](initialization-2304.json) · [Reassemble the checksummed data increments](restore_ward_extension.py)

Run the two extensions from this directory. Each reassembly verifies the original rows and the digest of the full balanced checkpoint.

~~~sh
python3 -B restore_ward_extension.py primary primary5120.rows.gz
python3 -B analyze_mass_scan.py primary5120.rows.gz
python3 -B cross_chain_ward.py primary5120.rows.gz
python3 -B restore_ward_extension.py extended extended2304.rows.gz
python3 -B initialization_scan.py extended2304.rows.gz
~~~
