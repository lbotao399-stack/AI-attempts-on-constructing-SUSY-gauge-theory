# Full-period Wilson–Majorana measurements

Issue 149, B08.3, PR 207. Li Botao, human operator. OpenAI Codex, calculations and implementation, with separately attributed internal AI reviews. Input `f9217440b372fd8491032c0b62f4203ef662f6ef`. The original numerator and denominator involve two independent spatial-source averages. The prescribed separation is $N/3$, with centered differences at $N/3\pm1$, an antiperiodic temporal gluino and $\beta=4\log N$.

## Both endpoint masses on the first two periods

The [eight cluster records](validation.rows.gz) cover the four spatial fields below at both $m=\pm1/2592$. They include all four source residual enclosures, six outward-rounded real trace enclosures, and all twelve one-link response solves. Each field was generated with eight pure Wilson heat-bath sweeps on 32 threads. The fields are diagnostics of the two initializations.

| Period | Separation | Start | Seed | Strict lower bound for $\operatorname{Re}D_0$ |
|---:|---:|---|---:|---:|
| 36 | 12 | Cold | 16000320 | $19/10000$ |
| 36 | 12 | Hot | 16000321 | $22/10000$ |
| 39 | 13 | Cold | 16000322 | $17/10000$ |
| 39 | 13 | Hot | 16000323 | $25/10000$ |

The exact dyadic lower endpoints are stored as `spatial_gap` in each record. Each exceeds $1/600$. Thus on these four spatial fields and for every choice of temporal links, $\operatorname{Re}D_m>(1/600-1/2592)I$ on the entire mass cap. Each oriented vacuum Pfaffian is strictly positive. [Coercivity and orientation](spatial_gap.md) · [Independent spatial review](spatial_review.md)

For two specified fields, divide each history's signed source polynomial by its own oriented Pfaffian. The sign of each resulting product equals the raw sign on these fields. In the table each entry gives the sign of the original directed denominator $c_1\tau_2-c_2\tau_1$ followed by the sign of the numerator $s_2\tau_1-s_1\tau_2$. The $c,s$ rows come from the first field and the $\tau$ row from the second. Products use exact rational interval arithmetic on the stored dyadic enclosures. The signs are the same at both endpoint masses.

| Period | Cold, cold | Cold, hot | Hot, cold | Hot, hot |
|---:|:---:|:---:|:---:|:---:|
| 36 | $+,+$ | $+,-$ | $+,+$ | $-,-$ |
| 39 | $-,+$ | $+,-$ | $+,+$ | $-,+$ |

In particular, on physical-size sampled fields the negative bare mass can have positive sea orientation while the ordered Ward kernel takes either sign. The cross terms have opposite numerator signs at both periods. They must both enter a symmetric two-history average. The table does not determine which sign dominates after spatial and temporal integration.

## Complete sea correction on one link

Twelve inverse columns give the rank-eight update on a temporal link disjoint from the source and sink clovers. Its normalized signed Pfaffian and cofactor are polynomials, including at singular replacement links. Exact angular cubature in real arithmetic integrates this conditional sea dependence. On the four stored fields its binary64 estimate of the conditional vacuum ratio lies between $997/1000$ and $1$ at both masses. The exterior field still retains its own Pfaffian. The outward-rounded certificates concern the original fixed-field readouts. [Cubature and normalization](conditional_review.md) · [Quadrature driver](conditional.py)

## Reproduction

Use Python with NumPy, SciPy and SymPy, a C++17 compiler, and the pinned source objects for the direct reference checks. The compiler command for the cluster certificate was `g++ -std=c++17 -O3 -fopenmp -fno-fast-math -ffp-contract=off`. The gauge generator uses the standard library's random-distribution implementation and the OpenMP thread layout. The stored rows replay independently of a fresh gauge generation.

```sh
python3 -B replay_periods.py
python3 -B check_link.py
python3 -IB certify_check.py --side 3 --spatial-endpoint -1
python3 -IB certify_check.py --side 4 --spatial-endpoint 1 --openmp --cxx g++
```

The [temporal marginal theorem](temporal_marginal.md) separately gives positivity of the signed vacuum after spatial integration for every prescribed temporal field on a shrinking negative mass interval along logarithmic running. [Independent review](../reviews/temporal_marginal.md)

The [positive finite-range sea and normalized source comparison](local_sea.md) carries the full $2k$-row error through the recovered October gauge push. [Kernel-checked push](OctoberSeaError.lean) · [Independent review](../reviews/local_sea.md)

The [global log-Pfaffian measurements](full_sea.md) use 64 probes per physical field at each endpoint. The cold-minus-hot empirical log-weight differences exceed 10000 at both masses and periods.
