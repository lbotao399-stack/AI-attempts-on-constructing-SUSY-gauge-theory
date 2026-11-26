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

### The first 64 independent chains

The 64 seeds returned 1,722 complete checkpoints with 53,056 residence-weighted base-mass states. Every recorded base sign was positive. Successive states belong to the same Markov chain. All seeds reached step 448, and the longest reached step 1,120. For common steps 225–448, the full clover probe gave the following at $m=-1/5184$. The parenthesized number is the delete-one-chain jackknife dispersion of the ratio, with the elementary channel means recomputed after each deletion.

| $\beta$ | Start | Chains | Ward denominator $\delta$ | Ward mass (dispersion) |
|---:|---|---:|---:|---:|
| 4 | Cold | 16 | $-0.000181716$ | $4.745\ (1.277)$ |
| 4 | Hot | 16 | $-0.000163734$ | $5.721\ (1.263)$ |
| 8 | Cold | 16 | $-0.000042474$ | $4.210\ (3.570)$ |
| 8 | Hot | 16 | $-0.000035691$ | $7.261\ (3.891)$ |

At each coupling the pooled full-probe numerator was negative at all three sampled masses in both common windows, steps 1–224 and 225–448. The pooled magnetic-minus-electric Ward mass on the second window was $0.206$ at $\beta=4$ and $0.164$ at $\beta=8$, with corresponding chain dispersions $0.262$ and $0.243$. The measurements give no resolved splitting or bracket for the critical mass. The replay reports all three probes, both evaluation windows, both initializations, the endpoints and the leave-one-chain denominator extrema. [Raw checkpoints](ward-a8-first.rows.gz) · [Replay](analyze_first_chains.py)

### Four translated sources and a wider bare-mass scan

With `WARD_SOURCES=4`, a single Hermitian factorization solves the 48 original point-source columns at spatial positions $(0,0,0),(0,3,3),(3,0,3),(3,3,0)$ on time slice zero. Each even/odd reconstruction uses its own source clover. The four positions form a translation subgroup. Their equally weighted mean preserves each elementary signed channel, and they count as one observation of the gauge field.

With `WARD_MASS_SCAN=yes`, successive groups of four seeds use $m=-1/5184$, $\beta m=-2$, $\beta m=-3$, and $\beta m=-4$. Every base mass has its own determinant-corrected dynamics. The two reweighted endpoint masses are $m\pm1/5184$. At $\beta=4$ the lowest center is $m=-1$, the boundary of the strict transfer-positivity condition $m>-1$ cited in the original construction. The wider mass measurements use the finite Grassmann observables. [Independent 48-column check](check_four_origin_ward.py) · [Independent AI scope review](four_origin_ward_review.md)

### Bare inverse moments and the 64-chain mass scan

In the physical unblocked Wilson ensemble, a pair of disjoint plaquettes gives an extreme-value estimate for the Hermitian part of the massless bare operator. For every fixed positive power, the corresponding inverse operator moment grows at most as that power of $1+\beta$ at logarithmic running. The separated-source bound extends to the negative mass interval in the proof. The Ward numerator and denominator each require control at the critical mass. [Two-plaquette estimate](bare_wilson_plaquette_gap.md) · [Massless inverse moments](bare_wilson_inverse_moments.md) · [Independent AI review](bare_wilson_plaquette_review.md)

The first 512 steps from each of the 64 four-origin chains give exactly 32,768 residence-weighted base states. All recorded base signs were positive. Eight chains contribute to each coupling and base-mass group, including four hot and four cold starts. For steps 257–512 the **full-probe numerator** in the pooled signed estimate was negative at all eight tested centers. The points at the widest mass separation are from different chains at different bare masses. The source solves on all proposed and retained fields in this checkpoint had residuals below $4.81\times10^{-15}$. Each parenthesis below gives the delete-one-chain jackknife dispersion of the pooled full-probe Ward mass.

| $\beta$ | $m=-1/5184$ | $\beta m=-2$ | $\beta m=-3$ | $\beta m=-4$ |
|---:|---:|---:|---:|---:|
| 4 | 4.197 (0.557) | 3.654 (1.435) | 1.430 (0.765) | 0.730 (0.381) |
| 8 | 3.529 (0.628) | 8.482 (5.742) | 1.691 (0.387) | 0.586 (0.521) |

The pooled denominator was negative in every leave-one-chain deletion in this window. The sign of the numerator gives no bracket between these centers. Equilibration and a cutoff-uniform Ward denominator remain open. The replay retains both initializations, the first 256 steps, both reweighted endpoints, all three probes and the magnetic–electric splitting. [Original CRC-checked records](ward-a8-four-origin-512.rows.gz) · [Replay](analyze_mass_scan.py)

~~~sh
python3 -B analyze_mass_scan.py ward-a8-four-origin-512.rows.gz
~~~

The follow-up at $\beta=8$ uses three additional mass centers, $\beta m=-5,-6,-7$, with four independent initializations per center, two hot and two cold. The seed pairs start at 810002, 810006, 810010, 810014, 810018 and 810022, in this order repeated over the three mass centers. Set `WARD_SCALED_MASS` to the chosen integer. The proposal, four source positions, endpoint displacements and sign normalization are those of the first mass scan. These centers were selected after the first 512-step comparison.

### Distinct-chain products at 1,536 steps

In the 64 primary chains all 98,304 residence-weighted base states had positive Pfaffian sign. The largest original point-source residual across all recorded base-mass proposals was below $7.87\times10^{-15}$. At each coupling and mass center there are four hot and four cold starts. For steps 769–1,536 the full-probe numerator and denominator were negative at all eight centers, both in the pooled signed calculation and after each single-chain deletion in the calculation below. On this window the eight distinct-chain full-probe numerators range from $-0.001363$ to $-0.000191$ (outward-rounded bounds). The eight corresponding upper endpoints across the single-chain deletions are all strictly negative. These finite runs supply no mass bracket.

For each chain first take its residence-weighted average elementary channel multiplied by the base Pfaffian sign. In each Ward determinant evaluate each product with its two factors drawn from **different chains**. Average over distinct ordered pairs within hot starts, both ordered hot/cold combinations, and distinct ordered pairs within cold starts, giving each group of pairs one quarter of the weight. This retains equal hot and cold weights on deleting a chain. Independence eliminates same-chain product bias for the product of the two finite-window mean channels with this prescribed mixture. At stationarity the two determinants so obtained carry the same squared mean-sign factor relative to the original normalized Ward determinants. The stratified delete-one-chain dispersion adds the variances from deleting within each initialization, with its own usual factor. The Markov steps and the four spatial origins within a field are correlated. The mass extensions at $\beta m=-5,-6,-7$ have separate seeds.

[CRC-checked 1,536-step checkpoint](ward-a8-four-origin-1536.rows.gz) · [Original signed channels and endpoint replay](analyze_mass_scan.py) · [Distinct-chain products and dispersions](cross_chain_ward.py)

The three follow-up centers at $\beta=8$ now each have four complete 128-step chains. The negative base-state counts were $0/512$ at $m=-5/8$, $121/512$ at $m=-6/8$, and $128/512$ at $m=-7/8$. All 249 negative states came from two hot starts. At $-6/8$ chain 810019 changed orientation in its last 32-step group. At $-7/8$ hot chain 810011 retained negative orientation throughout, and hot chain 810023 retained positive orientation. Their signed weight sums cancel exactly in each common half-window. The replay preserves the unnormalized elementary channel means and both determinants, and writes `null` for an undefined signed normalization or ratio. It also gives the matched endpoint secants and delete-one-chain dispersions. The pooled full-probe numerator at $-6/8$ in steps 65–128 was $9.53\times10^{-7}$ after rounding upward, with chain dispersion above $1.09\times10^{-4}$. The two hot-start sectors prevent a resolved physical sign bracket from this checkpoint. [CRC-checked 12-chain data](ward-a8-extended-128.rows.gz) · [Extended replay](analyze_extended_ward.py)

The two regenerated hot fields have rigorously negative charge-normalized Pfaffians on the $6^4$ thermal torus. At $m=-3/4$ the negative inertia is 3890; at $m=-7/8$ it is 3886. Independent shifted-factor enclosures on the Mac extend each sign to a positive-measure field neighborhood and a mass interval of half-width $2^{-16}$. At every mass in either interval the full twelve-column inverse at each site has finite first absolute moment and infinite second moment under absolute-Pfaffian sampling. The [four-origin residue calculation](finite_inertia/ward_residues/README.md) verifies the physical clover projections at both centers. [Fields, proof and arithmetic replay](finite_inertia/README.md) · [Second-moment theorem](finite_inertia/point_source_second_moment.md)

All 64 primary chains reached 2,048 steps with 131,072 positive base-state signs. For steps 1,025–2,048 the full-probe denominator and numerator remain negative at all eight centers in the pooled distinct-chain calculation and all its single-chain deletions. In the wider $\beta=8$ scan the three negative-state counts through step 384 are respectively 0, 121 and 219 out of 1,536 at $m=-5/8,-6/8,-7/8$. All negatives come from the two hot seeds. In steps 193–384, the respective contributions are 0, 0 and 27. At both deeper centers the magnitude of the pooled full-probe numerator in that second window is smaller than its delete-one-chain dispersion. [64-chain checkpoint](ward-a8-four-origin-2048.rows.gz) · [12-chain checkpoint](ward-a8-extended-384.rows.gz)

At $m=-3/4,-7/8$, the recorded delete-one-chain dispersions quantify the change in the fit when a chain is omitted. Each of the 18 elementary signed base channels and all 19 reweighting integrands at each endpoint have infinite stationary second moment under the corresponding absolute base law. A finite-variance standard-error interpretation of these elementary observations is excluded. The nonlinear determinant and ratio of ensemble means require their own analysis. At $m=-5/8$ the present residue theorem supplies no such conclusion. In the common 896-step record all three masses had zero negative observations in steps 449–896. Their total negative counts through step 896 were 0, 121 and 219 out of 3,584 per mass. [Physical residue proof](finite_inertia/ward_residues/README.md) · [896-step checkpoint](ward-a8-extended-896.rows.gz)

The [common three-mass sampler](bounded_ward.md) gives bounded inputs for the physical ratio and transports that bound through the October gauge push.

The common 2,048-step deeper scan resolves the signs of the measured determinants for every hot-start mixture. At $-7/8$ the last half-window numerator changes sign once as the hot-start weight varies. Its denominator stays strictly negative throughout the interval. [Exact initialization scan and 4,096-step primary data](initialization_scan.md)
