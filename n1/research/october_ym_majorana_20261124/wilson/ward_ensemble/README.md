# The compact two-projection Ward estimator at six sites per direction

On the $6^4$ torus take periodic gauge links, spatially periodic and temporally antiperiodic fermions, and the three clover probes at separation $t=2$. Fields use the original fundamental generators $-i\sigma_i/2$, Wilson price and signed Majorana normalization. The central bare mass is $-1/5184$. At the same gauge fields evaluate both endpoints $-1/2592$ and $0$. The inverse Wilson couplings are $\beta=4,8$. These are two fixed-volume measurements. [Source fields](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5fb/n1/research/team_20261124/b08/README.md) · [Electric, magnetic and full probes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be57/n1/research/wilson_compact_ward_root/README.md) · [Independent sampler review](ward_sampler_review.md)

**Oriented integral.** On the bipartite lattice let $K_{eo},K_{oe}$ denote the Wilson hopping blocks between the two parities. The positive on-site scalar is $4+m$. Eliminating the odd sites gives
$$
 H=\gamma_5[(4+m)^2 I-K_{eo}K_{oe}] .
$$
This Hermitian matrix has dimension 7,776. If $n_-$ denotes its negative inertia, the oriented Pfaffian sign is $(-1)^{(n_--3888)/2}$. Its log absolute value in the charge-normalized measure is $\tfrac12\log|\det H|$. The same pivoted Hermitian factorization supplies the full twelve point-source columns of the original Wilson inverse after reconstruction. The fundamental clover has all four oriented leaves. The electric, magnetic and full source contractions carry the two original spin traces. A separate two-site-period replay compares with direct full-matrix elimination for both Pfaffian orientations.

**Transition and statistics.** Start separate chains from the identity or from product Haar. Within each proposal, randomly permute the eight direction/parity blocks. Within a block, symmetric link proposals with independent masks use the Wilson action Metropolis test. Averaging over the orders pairs each order with its reverse and gives a reversible Wilson proposal. Apply one final absolute-Pfaffian-ratio test at $m=-1/5184$. The resulting stationary law is the original Wilson law weighted by the absolute bare Pfaffian. The signed base observables include the residence after every rejected proposal. For an endpoint, reweight by the signed endpoint Pfaffian divided by the absolute base Pfaffian. Average the elementary channels before constructing the Ward determinant or the ratio. This prescription measures the bare sign distribution in this ensemble. The sign fraction of the joint two-block matrix in the [fixed-final theorem](../averaged_gap/gauge_orbit_mean.md) requires its own measure.

**Pilot.** Four seeded chains, with both initializations at each coupling, used twelve preliminary Wilson sweeps and four determinant-corrected proposals apiece. All 20 checkpoint records passed CRC32. They contain 36 mass evaluations, including the starts and endpoint evaluations. All recorded signs were positive and the largest direct residual over the twelve original point-source columns was $1.759\,10^{-15}$ after upward rounding. These short chains check the computation; equilibration and an interacting critical mass require additional evidence. [Pilot values and seed records](ward-pilot.json)

The production chains use seeds 700000 through 700063, with both initializations at both couplings, 256 preliminary Wilson sweeps and proposal fraction one half. Each complete group of 32 steps reports the base signed channel sums, the negative-state count, the acceptance count, the current base field's measurements and both endpoint measurements. The array axes are probe (electric, magnetic, full), sink (mass field, central time derivative of the mixing current, central time derivative of the supercurrent) and projection (charge matrix, charge matrix times temporal gamma). The output line is JSON, one space and the decimal CRC32 of the JSON bytes. Finite-chain uncertainty and sensitivity to warm-up must be assessed separately for every proposed root.

Run the two checks with NumPy and SciPy or the LP64 LAPACK library provided in the A8 Miniforge environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B check_ward_sample.py
OPENBLAS_NUM_THREADS=1 python3 -B check_oriented_pfaffian.py
~~~

A single production-format chain can be replayed with the same worker inputs.

~~~sh
WARD_SEED=700000 WARD_WARM=256 WARD_STEPS=32 WARD_STRIDE=32 WARD_FRACTION=0.5 OPENBLAS_NUM_THREADS=4 python3 -B markov.py
~~~
