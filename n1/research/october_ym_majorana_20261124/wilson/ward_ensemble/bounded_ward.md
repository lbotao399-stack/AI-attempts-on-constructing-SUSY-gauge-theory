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
