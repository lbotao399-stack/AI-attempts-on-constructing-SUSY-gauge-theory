# A bounded estimator for the signed three-mass Ward system

Fix a finite even thermal lattice. For the three measured masses $m'=m-1/5184,m,m+1/5184$, let $P_{m'}$ denote the charge-normalized Pfaffian. The 18 scalar channels $O_{m'}$ and their four-origin averaging prescription are those of the [physical residue test](finite_inertia/ward_residues/README.md). For each mass use all 19 continuous functions $P_{m'}$ and $P_{m'}O_{m'}$. The marked functions extend across a zero by their Pfaffian minors. Define the positive sampling weight on the support by
$$
W(U)=\sum_{\substack{m'\in\{m-1/5184,m,m+1/5184\}\\\mathrm{measured\ masses}}}
\max\left(|P_{m'}(U)|,\max_{\mathrm{18\ channels}}|P_{m'}(U)O_{m'}(U)|\right).
$$
The simulated probability has product Haar density $e^{-\beta S_W(U)}W(U)/\int e^{-\beta S_W}W$, where $S_W$ is the sum of the original fundamental Wilson plaquette prices. Its normalizer is finite by compactness and positive because the thermal identity field has nonzero Pfaffian at the stated masses. Zeros of the base or endpoint Pfaffians form Haar-null analytic sets. The sampler's invertible-field formula gives the same integrals as the continuous minor definition.

For each mass every signed insertion divided by $W$ lies in $[-1,1]$. Exactly,
$$
\frac{\mathbb E[P_{m'}O_{m'}/W]}{\mathbb E[P_{m'}/W]}
=\frac{\int e^{-\beta S_W}P_{m'}O_{m'}}{\int e^{-\beta S_W}P_{m'}}
$$
whenever the signed partition integral is nonzero. The per-mass maximum of the 19 absolute normalized entries sums to one across the three measured masses on every field. One can form the Ward determinants directly from the bounded elementary means. Drawing the $\chi$ and $T_0$ factors independently gives
$$
\mathbb E\left[
 (P_{m'}\chi_0/W)(U)\,(P_{m'}T_1/W)(V)
 -(P_{m'}\chi_1/W)(U)\,(P_{m'}T_0/W)(V)
\right]
=\mathbb E[P_{m'}/W]^2\,\delta .
$$
Here $U,V$ are independent fields with the common probability, $0,1$ label the two stored spin projections, $T$ includes the centered time difference, and $\delta$ is the normalized physical Ward determinant for the selected probe from the [original measurement](analyze_first_chains.py). The same factor multiplies the numerator when one inserts its ordered $S,T$ channels. Each unnormalized determinant observation is bounded in absolute value by two, including where the integrated mean sign is small. Recovering its ratio still requires a nonzero Ward denominator.

**October conditioning.** Transport the positive envelope and each signed unnormalized density by the same original October push. Positivity gives pointwise $|\mathrm{push}(P_{m'}O_{m'}e^{-\beta S_W})|\le\mathrm{push}(We^{-\beta S_W})$ wherever the densities are defined. This holds for any finite composition and after integrating over any prescribed terminal event. It follows by the triangle inequality inside the original positive kernel integral. Thus conditioning on the output preserves the bound of one with the transported envelope. This calculation carries the bare Ward marks through the gauge kernels. The interacting locality estimate on the tuned trajectory remains open. [October push and density](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean)

**Transition.** The random-order Wilson sweep is reversible for $e^{-\beta S_W}$ times Haar. Correct it by accepting with probability $\min(1,W(V)/W(U))$. With fixed probability $h>0$ instead propose an independent product Haar field and accept with probability
$$
\min\left(1,\frac{e^{-\beta S_W(V)}W(V)}{e^{-\beta S_W(U)}W(U)}\right).
$$
On the support of the common measure this mixture dominates that measure times
$$
h\,\frac{\int e^{-\beta S_W}W}{\max_U e^{-\beta S_W(U)}W(U)}>0.
$$
Indeed both terms in the minimum dominate the proposed unnormalized density divided by its maximum. The finite-volume chain is uniformly ergodic. The displayed constant depends on the lattice and couplings. [Wilson sweep and detailed balance](ward_sampler_review.md)

The [implementation](bounded_ward.py) subtracts a common log Pfaffian and normalizes the signed insertions before summation. Each step records all three signs with their importance weights, all 54 signed channels, the trial solve residual and the acceptance decision. At a rejected step it records the retained observation again. From this directory, for a four-origin thermal chain at $\beta=8$, run

~~~sh
python3 -B bounded_ward.py --center=-3/4 --seed 818005 --steps 32
~~~

The two eight-step $6^4$ executable checks accepted six of eight independent Haar proposals at $\beta=0$ and eight of eight Wilson proposals at $\beta=8$. Their largest trial source residuals were below $3\cdot10^{-15}$ and $1.1\cdot10^{-13}$, respectively. All 57 components obeyed the envelope bound and a rejection repeated all retained components. These runs checked the transition implementation. The three October push lemmas produced identical object hashes against the independent source build and released Lean library. [Local run receipts](finite_inertia/ward_residues/bounded-check.json) · [Haar records](finite_inertia/ward_residues/bounded-818003.rows.gz) · [Wilson records](finite_inertia/ward_residues/bounded-818004.rows.gz) · [Lean source](finite_inertia/ward_residues/OctoberWardEnvelope.lean) · [Lean replay](finite_inertia/ward_residues/october-ward-envelope-replay.json) · [Independent AI scope review](finite_inertia/ward_residues/endpoint_bounded_ward_scope_review.md)

For a fixed patch the [conditional Haar proposal bound](finite_inertia/ward_residues/patch_moments.md) depends only on its size and the Wilson stiffness, uniformly in the exterior, mass and lattice size.

At $6^4$ and $\beta=8$, cluster job 5806662 ran one hot and one cold chain at each central mass. The first 96 proposals from each of the four chains give 388 records including the starts. On steps 49 through 96 the two independent chain means give positive full-probe denominator and numerator at $-3/4$, and negative values for both at $-7/8$. The cold and hot chains at the latter mass retained respectively zero and 48 negative states in that window. These are finite-chain values. The signed, fixed-separation Ward bracket remains open. [Frozen rows](bounded-first96.rows.gz) · [Cross-chain products and checks](analyze_bounded_ward.py)

Extending each of the same four chains to 224 proposals changes the denominator result at $-7/8$. For the central mass and the full probe the independent cross-chain denominator and numerator respectively have signs $(-,-)$ on proposals 1–112 and $(+,-)$ on proposals 113–224. The latter cold and hot chains retain respectively 0 and 112 negative Pfaffians. At $-3/4$ both determinants are positive in each half and both chains retain positive Pfaffians throughout the second half. The sign of the $-7/8$ denominator has not stabilized across these windows. [900 records including four initial fields](bounded-first224.rows.gz) · [Cross-chain calculation](analyze_bounded_ward.py)

The completed pilot has 294 proposals per chain. At each of the three masses at each center, an exact calculation asks how much absolute error in the four bounded channel means is compatible with both starts and with a zero determinant. The cold and hot means of one entry give intervals of radius $\epsilon$ about the two recorded values. Their common interval is clipped to $[-1,1]$. The smallest feasible $\epsilon$ for all four entries is half the largest cold–hot difference. The determinant is affine in each of its four entries separately, so its exact range on the common rectangle is given by its 16 vertices. The rectangles are nested as $\epsilon$ increases. Bisection over the rationals encloses the first radius permitting a zero with width at most $2^{-47}$. The calculation uses the exact decimal channel records, with every rejected proposal retained.

Across the two half-windows, six masses, three probes and two determinants, 63 of the 72 rectangles already contain a zero at their smallest feasible radius. For the full probe at each central mass, on steps 148–294 both numerator and denominator admit either sign at that radius. At $m=-3/4$ on steps 1–147, the full denominator alone is strictly positive there. Its first radius permitting zero lies strictly between $677054/10^8$ and $677055/10^8$. The common-error hypothesis has no measured stationary coverage probability. These tests concern the precision in the elementary means required to infer the sign of their determinant. [Completed four-chain checkpoint](bounded-first294.rows.gz) · [CRC validation and exact vertex and radius calculation](ward_sign_error.py)

**Every spatial origin.** With `--all-origins` the electric and magnetic source clovers are summed over all 216 sites on the time-zero slice before solving the original Dirac equation. There are eight right-hand sides, four for each probe. The source residual includes both checkerboard parities. Spatial translation symmetry preserves every physical signed mean. The positive envelope changes because it takes its maximum after the spatial average. The new and original laws are distinguished by the recorded source sites. [Eight-column solve](spatial_ward.py) · [Literal point-source tests](check_spatial_ward.py) · [Independent derivation and scope](spatial_ward_review.md)

In each ensemble the absolute-Pfaffian probability of a negative vacuum at a mass is the ratio of the mean negative part of the stored signed vacuum entry to the mean of its absolute value. Indeed the positive sampling envelope cancels in both integrals and the common normalizer cancels in their ratio. This target is independent of the source-origin choice. For a finite chain use both sums on the same retained states, including repeats. The maximal spread among the four such values, divided by two, is a necessary error radius for a common stationary value. [Exact rational comparison and matched initial fields](compare_origin_signs.py)

Slurm job 5824723 uses four chains at the same two masses and starts as the four-origin pilot. In each of the windows 1–32 and 33–64, the full-probe cross-chain denominator and numerator have signs $(-,+)$ at $-3/4$ and $(+,-)$ at $-7/8$. The fitted ratio is negative at both central masses. At $-7/8$ on steps 33–64 the cold chain retained 0 negative Pfaffians and the hot chain retained 29. Their corresponding observed fractions after absolute-Pfaffian reweighting are respectively 0 and a number strictly between $9914/10^4$ and $9915/10^4$. At $-3/4$ all 64 retained states of each chain had positive Pfaffian. The cold and hot counts are finite observations at the central mass. [All 260 checksum-protected records](full-origin-first64.rows.gz) · [Cross-chain replay with `--all-origins`](analyze_bounded_ward.py)

**Which signs persist under reweighting the same fields.** For two bounded four-entry source rows, form half the sum of the determinant with its two replica orders. This expression is bilinear in the two source rows. On either 32-step window at $-3/4$ every pair from the combined hot and cold clouds has strictly negative full denominator and strictly positive full numerator. Thus every probability mixture of the observed rows has both signs. At $-7/8$ in each window there are individual source rows with opposite denominator signs, and individual rows with opposite numerator signs. Both signs of each determinant are therefore attained by probability mixtures on the observed support. Restricting the pair to one row per start instead gives the same sign on all $32^2$ pairs for each of the eight mass, window and determinant choices. The [class sign test](../../october/terminal_ward_sign.md) consequently preserves these finite cross-chain signs at the trace-zero adjoint plaquette. Coverage of the stationary physical measure by these source rows remains unverified. [Exact sums, pair extrema and individual witnesses](plaquette_class_margin.py)

From this directory the following commands reproduce the finite comparison.

~~~sh
python3 -B analyze_bounded_ward.py full-origin-first64.rows.gz --all-origins
python3 -B ward_sign_error.py full-origin-first64.rows.gz --all-origins
python3 -B compare_origin_signs.py bounded-first294.rows.gz full-origin-first64.rows.gz
python3 -B plaquette_class_margin.py full-origin-first64.rows.gz --all-origins
~~~

The full fine Wilson integral also has a finite sign test using positive plaquette Taylor weights and exact quaternion Haar moments. At the pilot stiffness the degree-64 expansion has relative weight excess below $2^{-50}$ on two complete fields. For the preselected physical times on the October sequence the ratio of the root-mean-square original Ward insertion to its signed mean has logarithm bounded by $CV\beta^{-2/3}(1+\log\beta)^6$. Independent sampling of the pure gauge input gives subexponential expected arithmetic work in the volume for each fixed sign-error probability. [Finite sign certificate](fine_ward_cubature.md) · [Second moment and independent sampling](independent_ward_sign.md)

The [fine mass-interval test](fine_ward_cubature.md) uses rational polynomial root counting to certify a fitting determinant on an entire mass interval whenever the three computed moment inequalities hold. The physical finite-lattice moments at the pilot masses have not been computed.

The complete all-origin checkpoint contains steps 0 through 512 for each of the four chains of job 5824723. The 2,052 original records pass their CRC32 checks and name all 216 spatial origins. Across the two centers, three adjacent masses and two 256-step windows, all twelve full-probe numerator intervals in the common-error test contain zero. The centers $-3/4,-7/8$ lie outside the original physical mass cap. The matched four-origin archive ends at step 294. Its first decision differing from the all-origin path is at step 134 in seed 819003. The other three seeds agree through 294. [Original records](full-origin-first512.rows.gz) · [Independent-chain channels](analyze_bounded_ward-512.json) · [Numerator error intervals](ward_sign_error-512.json) · [Plaquette-conditioned result](plaquette_class_margin-512.json) · [Matched paths](origin-comparison-294-512.json) · [Twelve-column all-origin reconstruction](origin_orbit.md) · [Distinct AI review](origin_orbit_review.md)
