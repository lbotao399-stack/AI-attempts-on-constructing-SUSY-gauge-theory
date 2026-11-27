# Four genuinely noncentral axial attachment rows on the native 20-edge loop

Same actual 43-odd restricted right-side law of the second width-five block, 181 real C1 factors and seven actual sources. Enable original separator B1=(5,3,8,3) in addition to B0/B2/B3. At B1 the literal four-link clean h=6 arm and attachment (5,7,8,3) are independently replayed from original graph, not a copy of either 14-link outer. All four original separator pins are arguments. Fixed pin alphabet: 0=e0, 1=(3/5,0,0,+4/5), 2=(3/5,0,0,−4/5), 3=(−3/5,0,0,+4/5). Eight original-order B0/B1/B2/B3 contexts are evaluated: 0000, 1011, 1111, 2222, 1311, 1131, 1113, 3111. The last six are fully noncentral. This is not all 81 states, and 47 other right-half odds still pinned.

## Actual short branch, not outer dipole assumption

For a clean arm with d native h6 links, its ell branch profile divided by the corresponding common positive scalar profile is at most (2ell+1)b_ell^d, b_ell=2/[2^ell(ell+1)!(2ell+1)!!]. This is pointwise after positive radial integration of the identical physical fields, not interpolation. Angular dependence of the exact conditional profile at the last real F is within factor two, so conversion to an error relative to the full exact profile needs at most a further factor of two. For B1 specifically d=4. Retain all its ell=0,1,2,3 coefficients. The geometric ell≥4 tail including physical angular multiplicities is <5.315e−23 relative value. For raw differentiated channels a 10^9 multiplier covers native branch k effects, true global score envelopes (all seven phases) and same-law quotient transport. Earlier both 14-link clean arms retain only ell≤1 with their own <1.068e−30 value bound; these different cutoff choices are explicit in the executable.

At all+ the actual B1 short-arm ell2/ell0 at exact u=0 lies in [6.3046572249582e−15,6.3046572262230e−15]; both independently chosen odd radial rules have the same exact zero radial point. The diagnostic ratio uses positive-sector finite-model tail relative to the leading physical projection coefficient and pad 1e−10. It is strictly nonzero and retained, not a dipole impersonation. It need not be large in the total normalized kss.

## Four true ordered arc contractions and physical error

Actual cyclic attachment order is B0→B1→B3→B2→B0. The source-bearing B0 row keeps all relevant conditional p,s,ss and k duals, and the three distinct clean branch profiles are passed into three different local multiplication matrices at common conserved m. For B1 use exact P_j(T_m) on j≤3. For B2/B3 use exact diagonal/dipole with changes of ell by at most one; no substitution of zero for the B1 higher transitions. Precompose the three arcs from B1 to B0 through both long outer profiles, preserving their actual modal offdiagonals and directed radial dependence. Then close against the remaining physical arc and both B0/B1 local multipliers, summing all conserved m=0..ell with correct ± multiplicity and all allowed ell transitions. Each shared radial measure used once. No separately normalized limb law or eigenmode independence.

Core exact tail and physical Taylor model as in the two/three-row papers: finite F to degree24, exact Cheb-II radial (125 and independently 131) and retained core ell≤12 vs13. The two adjacent ring primitive bonds have a common unmarked axial auxiliary; the primitive omission is the same proven squared-mode remainder, not a separate independent tail per bond. The C1 exact spectral remainder bounds and finite polynomial errors are propagated with rational directed six jets. All 48 raw interval pairs overlap. Prior three-active-state 1011 and 0000 central exact results independently overlap. Mac primary 27.39s wall and 176.25 MB max RSS.

## Results

All four +axis pins: log_s [0.020048663454,0.020048663457]; log_ks [0.027401246321,0.027401256202]; log_kss [−6.160900047942,−6.160898761506]. Conditional omission of first source channels removes strictly [−.001098717248,−.001098716611]. Common axis reversal (2222) flips first conditional derivatives, as required, and preserves kss.

Each independent noncentral boundary change was measured:
- B1 scalar-only flip (1311): log_k change [−1.184299437362,−1.184299301326].
- B2 or B3 scalar-only flips (1131 / 1113): each has separate computation, log_k change [−1.183999548451,−1.183999412383].
- B0 scalar-only flip (3111) changes mixed kss to [−6.160250134674,−6.160248864480], a strict disjoint interval.

No directed sign asserted on the tiny kss differences from B1/B2/B3 alone. The live mixed output and s/sk normalization of the entire tested law are strict. This is the actual 20-edge loop for these eight states, not the full half.

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_4ax_data.py "$n" > "native48_orbit_shell_sixth_4ax_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_4ax.cpp -framework Accelerate -o /tmp/c16-sixth-4ax
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-4ax native48_orbit_shell_sixth_4ax_input_125.txt 12 > native48_orbit_shell_sixth_4ax_raw_125.csv 2>native48_orbit_shell_sixth_4ax_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-4ax native48_orbit_shell_sixth_4ax_input_131.txt 13 > native48_orbit_shell_sixth_4ax_raw_131.csv 2>native48_orbit_shell_sixth_4ax_raw_131.log
    python3 native48_orbit_shell_sixth_4ax_exact.py > native48_orbit_shell_sixth_4ax_exact.json

Short-profile diagnostic read from both logs by exact verifier, keep them with raw CSV and previous controls. No GPU/sampling/publication.
