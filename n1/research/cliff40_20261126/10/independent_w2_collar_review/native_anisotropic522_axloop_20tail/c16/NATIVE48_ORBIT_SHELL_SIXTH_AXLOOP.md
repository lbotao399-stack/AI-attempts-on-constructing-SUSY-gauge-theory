# Native 20-edge loop with noncentral axial boundary and exact m feedback

Same previously audited 43 released right-half odds and 181 affected C1 factors, all seven true source insertions; no source/label shift from the central-loop packet. Two physical separator legs are noncentral: B0=(5,3,4,3), B3=(13,15,8,3), with remaining B1/B2 fixed at exact e0. Their actual separate ring attachment vertices are A=(5,7,4,3) and B=(3,7,8,1). Six fixed contexts evaluated: all-center legacy control and five genuine noncentral two-leg choices. Boundary alphabet 0=e0, 1=(3/5,0,0,+4/5), 2=(3/5,0,0,−4/5), 3=(−3/5,0,0,+4/5). Actual chosen state pairs are 00,11,12,21,22,31. This is not the full 81 four-leg states; 47 right-half variables are also still pinned.

## Mode-mixing angular loop, not invariant static source

Every off-ring conditional path contracts axial Legendre jets as in the earlier true TT, preserving p, raw s and ss, and all k duals. Off-ring geometry is checked unary-path with a free source-neutral leaf at the reintroduced even auxiliary. The only marked branch joins A; B carries a separate unmarked but angle-dependent mode profile, so the ring is no longer diagonal in ell. All other ring multipliers are purely radial. Partition the true ring into its two ordered physical arcs between A,B; cache outward radial duals for each ell. Do not independently normalize or factorize the two arcs.

For fixed m the exact orthonormal multiplication operator T_m = cos(theta) obeys coefficient a_l = sqrt((l²−m²)/((2l−1)(2l+1))) between l−1 and l. Use the exact Legendre recurrence for P_j(T_m) on extended support up to 2L+3. Selection parity of j,l,p and triangle |l−p|≤j≤l+p used only for exact zeros. At A and B convert every local zonal Legendre polynomial jet into these matrices between ell and ell'; feed local radius measures once. Final trace sums both ell channels, every m=0,…,min(ell,ell') with multiplicity 1 for m0, 2 for both ±m. Each arc radial matrix projection includes the actual kernels and radial sites, none replaced with a low-order scalar. The two attachment matrices and arcs must close against one another. All off-ring first/second marks survive into the loop.

## Directed original-kernel error

125 Cheb-II points at ell≤12 and independent 131 at ell≤13. Maximum physical local finite polynomial degree remains 237 (node measure degree at least 249); finite kernel F through degree 24 and primitive e^uv degree24 times i_l terms through j=12. All 36 raw directed windows overlap. Base F angular cap uses separate exact universal vs h6 MLR estimates on the real 2 and 43 edge counts. Exact polynomial projection errors use (L+1)^2 amplification and a 1e−18 uniform C1 Taylor remainder; 2e−16 covers both numerical orders. The original primitive kernel has separate positive radial/angular tail bounds.

Important correction: the two primitive bonds on the ring pass through the same wholly axial source-free even auxiliary (5,8,6,3). Its attached released leaf is radial and unmarked, so the off-ring primitive's outgoing mode is exactly l=0; it has no angular omission. The two ring primitive bonds compose while preserving the same l at their intervening auxiliary. Each primitive pointwise kernel is ≥e^−2 times its monopole and its l-mode/monopole ratio ≤e/(2l+1)!! by Rodrigues. Hence the pair kernel relative l coefficient is at most e^6/((2l+1)!!)^2, not a sum of two unsquared tail errors. Including trace coefficient and summing geometric remainder l≥13 gives <8.640e−25 relative value. A 10^9 multiplier covers any one k and two s raw insertions, their global score envelopes and absolute product changes; pad all raw normalized channels by 1e−15 beyond the separate finite model bounds. Actual rational six-jet raw pads then at most 1.06713e−7 (kss). Midpoint-radius interval GEMM only used for radial arcs; all local angular coefficient intervals are outward.

## Physical results

For both +axis pins with positive scalar (state 11), conditioned log_s is [0.020048663454,0.020048663457], log_ks [0.027401246444,0.027401256079], log_kss [−6.160900043220,−6.160898766239]. Axis reversal of both noncentral pins flips first s and ks but leaves log_kss, as demanded by exact rotational conjugation. At fixed boundary the correction -2 log_s log_ks is strictly [−.001098717237,−.001098716622]; independently zeroing linear channels at branch boundaries would be wrong. Changing only B0 scalar sign (state 31) gives kss [−6.160250130269,−6.160248868686], strictly disjoint. Noncentral orientations at B3 can yield differences below directed resolution; no sign is claimed on their own cross derivatives. At all-center the loop value of log_k and log_kss overlaps the independently verified prior diagonal-mode calculation.

## CPU replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_axloop_data.py "$n" > "native48_orbit_shell_sixth_axloop_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_axloop.cpp -framework Accelerate -o /tmp/c16-sixth-axloop
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-axloop native48_orbit_shell_sixth_axloop_input_125.txt 12 > native48_orbit_shell_sixth_axloop_raw_125.csv 2>native48_orbit_shell_sixth_axloop_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-axloop native48_orbit_shell_sixth_axloop_input_131.txt 13 > native48_orbit_shell_sixth_axloop_raw_131.csv 2>native48_orbit_shell_sixth_axloop_raw_131.log
    python3 native48_orbit_shell_sixth_axloop_exact.py > native48_orbit_shell_sixth_axloop_exact.json

Main six states 8.15s wall, ~146 MB peak RSS. Inputs and controls are pinned in preceding native-cycle and four-boundary work. No sample, GPU or publish. Full axial 81 work needs four angular attachment rows and cannot use the current two-arc closure unchanged.
