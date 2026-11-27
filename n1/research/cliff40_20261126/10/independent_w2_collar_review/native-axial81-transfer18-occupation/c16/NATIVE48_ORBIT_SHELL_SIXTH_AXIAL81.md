# Full 81-state actual axial table for the native 20-edge loop

This closes the earlier partial four-attachment table, not the full right half. Exact original 20-edge loop, 43 released right-side odds, all seven true marks, 181 affected C1 factors. Remaining 47 right-side odds stay pinned. Actual separator arguments (5,3,4,3), (5,3,8,3), (13,15,4,3), (13,15,8,3). Every grid coordinate chooses one literal quaternion: 1=(3/5,0,0,+4/5), 2=(3/5,0,0,−4/5), 3=(−3/5,0,0,+4/5). Full Cartesian 3^4=81 observed by direct CPU contraction twice; no inferred cells and no called arbitrary nonaxial state.

## Memoization that preserves actual field identities

Original physical ring order B0→B1→B3→B2→B0, distinct actual branch and local field identities. Construct the exact six-jet branch shape once per real boundary value at each native attachment. Reuse is exact because before closure components touch only through the ring, each has fixed exact other spins and native signs; no sharing across unrelated limbs. Memoize twelve useful profile/attachment payloads in three passes (each pass computes the same requested boundary index at each leg). Conditional multiplication P_j(T_m) and k-source duals cached by native attachment boundary state/j/m. The short B1 arm uses ell≤3; both outer 14-bond physical clean arms ell≤1, same proven tails as the preceding four-attachment paper.

For each of nine true outer state pairs (B2,B3), recompute the exact grouped radial closure kernels through both actual outer local matrices, not cloning rotational outputs. Feed all three B1 states through the same composed radial kernel simultaneously; then contract all three B0 six-jet payloads at the required marked row. No per-limb normalization. Accumulate the exact retained m=0,1,2 sectors with ± multiplicities, and all required core l transitions l≤10 (independent control l≤11). Each cell's six raw channels were independently evaluated, although they share precalculated linear kernels. No stochastic reuse.

## Physics-tied angular aperture and raw error

For a fixed radial tuple, Fourier m is conserved around the actual ring even at facet multiplications, because all boundary pins, conditional source and phase orientations are collinear. Every path with |m|≥3 requires l≥|m| on **all** actual ring links, not just at the boundary. The 11 retained edges represent nine real C1 projections and two adjacent physical primitive SU2 links. For C1 bound original λ_l/λ0 by b_l=2/[2^l(l+1)!(2l+1)!!]; primitive bound by a_l=9/(2l+1)!!. Both bounds also dominate retained positive finite polynomial spectral values relative to the true λ0 (allowance in primitive constant). Put trace norm on one C1 factor and operator norm on all others. Thus angular absolute omitted contribution relative to the common positive radial reference is at most the sum of 2 b_m^9 a_m² per m before ± duplication, times conditional multiplication norms. Reference denominator comparison: each full C1 at fixed angle ≥λ0/2, each primitive ≥λ0/9; each actual marked or unmarked attachment's positive base >= half its own radial angular mean thanks to its last clean physical link. Original-vs-finite effects bounded separately; finite attachment sup norm ≤3 times exact mean. Allow total conservative factor 10^16 for same radial normalization, signed source sup norms, k and kss insertions and finite projection slack. The sum over |m|≥3 is bounded by initial m=3 term times eight (trace, ±, geometric). Exact check gives <5.471e−22 *relative to exact Z for every raw channel*. This argument does not set higher m to zero on an edge based on a boundary's average.

Core l cap through 10 uses h=6/h=2 actual C1 spectral bounds. The actual pair of primitive ring links shares unmarked axial auxiliary, so its combined omitted value factor is <3.354e−19 from the squared eigenvalue decay, not separate cut truncations. The auxiliary's off-loop leaf is source-clean and purely radial; primitive angular mode there is exactly l=0. Compound pair raw k derivative remainder ≤(2*11+100) times its value cap. Apply channel-specific physical global score envelopes M≤7, E≤2500 (incl. +121 centered k) to propagate this unmarked pair perturbation: s/ss multiply M or M²+M; k/mixed jets include derivative perturbation of the compound kernel, not learned score. Exact same-law rational Taylor arithmetic plus branch cutoff and magnetic tail give normalized Z model radius <6.397e−14 and normalized original raw kss model radius <1.068e−7. Interval GEMM/finite kernel rounding outside those model bounds is also enclosed.

125-point and 131-point exact Cheb-II rules, separate l=10 and11 high-order certificates, yield all 486 raw channel overlaps. They share input state roster but not radial quadrature or angular truncation order. Separately all six directly contracted noncentral cases from prior full-m four-row code overlap (different calculation). Eight positive-radius signed reversal pairs in the grid obey exact conjugation: conjugate every quaternion by a 180-degree spatial rotation taking the source axis to its negative. All original e0 pins/scalar signs and base interactions stay fixed, s and ks change sign, other raw derivatives remain unchanged. Both cells of each pair themselves compute directly; negative scalar states whose flipped axis falls outside the alphabet are not counted as extra checks.

## Outputs

- Actual log_kss envelope across all 81: [−6.160900559458,−6.160248345661], all negative.
- All+ representative log_kss [−6.160900538164,−6.160898271445], log_s [0.020048663453,0.020048663457], log_ks [0.027401244088,0.027401258435]. Zeroing first jets would remove [−.001098717393,−.001098716466].
- Marked B0 scalar flip yields disjoint kss. All 81 conditional first and mixed-first signs track the actual B0 axis. No claim of arbitrary four-quaternion axes or full 90-odd marginal.
- Main 11.92s wall, 156.7MB; second 15.28s, 200.2MB. CPU only, no samples.

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_4ax_data.py "$n" > "native48_orbit_shell_sixth_4ax_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_81.cpp -framework Accelerate -o /tmp/c16-sixth-81
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-81 native48_orbit_shell_sixth_4ax_input_125.txt 10 > native48_orbit_shell_sixth_81_raw_125.csv 2>native48_orbit_shell_sixth_81_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-81 native48_orbit_shell_sixth_4ax_input_131.txt 11 > native48_orbit_shell_sixth_81_raw_131.csv 2>native48_orbit_shell_sixth_81_raw_131.log
    python3 native48_orbit_shell_sixth_81_exact.py > native48_orbit_shell_sixth_81_exact.json

Requires preceding 4ax geometry and original C1/source helper, interval and exact nodes, original half angular helper and prior full-m 4ax exact output. No publishing.
