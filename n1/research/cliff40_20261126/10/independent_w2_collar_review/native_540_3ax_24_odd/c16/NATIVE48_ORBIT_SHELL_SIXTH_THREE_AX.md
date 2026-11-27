# Three independently pinned actual axial attachments on the native 20-edge loop

Same native 43-odd right-side restricted law, 181 actual C1 fields and all seven sources. In addition to B0=(5,3,4,3), vary both actual outer separator legs B2=(13,15,4,3) and B3=(13,15,8,3), holding only B1 at e0. Their distinct loop attachment rows are (5,7,4,3), (3,7,4,1), (3,7,8,1). Both outer branches audited from literal spokes are source-clean h=6 paths of 14 bonds each. Boundary alphabet 0=e0, 1=(3/5,0,0,+4/5), 2=(3/5,0,0,−4/5), 3=(−3/5,0,0,+4/5), in actual B0/B2/B3 order. Eight real configurations: 000,101,111,222,131,113,311,132. Not a full 81-state table or full 90-odd half.

## Hard outer tail, then exact three-row angular feedback

The branch transfer is scalar radial at every non-boundary outer site and diagonal in angular l. Its relative l amplitude after 14 consecutive native C1 links is bounded by (2l+1)b_l^14, where b_l=2/[2^l(l+1)!(2l+1)!!]. This follows pointwise under the nonnegative common radial integral: the exact same path weights recurrently multiply each modal ratio λ_l/λ_0. It is not a no-coupling ansatz. At the last physical C1, fixed radial orientation can change the full branch by at most a factor two, giving branch exact pointwise weight ≥ half its monopole. Combining all l≥2, the two distinct branches have total relative omitted amplitude <1.068e−30. Raw k also controlled by at most 14 replacements by (16+2l) times the mode bound plus actual local radial k envelopes. A loose global factor 10^10 covers primitive scores, mixed product and small normalization, resulting <1.068e−20 on raw normalized channels. No source is lost; the seven original marks are all in the remaining physical marked branch.

Retaining each outer branch's exact scalar and dipole yields angular transitions Δl∈{−1,0,+1} in its actual attachment row at each conserved m. The marked row is not reduced that way; all its rank 0/1/2 source effects and retained orientation moments feed exact P_j(T_m), with T_m = cos(theta) on orthonormal spherical harmonics. Compose three true ordered radial arcs and three same-m local matrices, with all m up to the retained l; positive m multiplicity two uses real conjugation symmetry. Precompose the two adjacent arcs around the final outer row's radial scalar/dipole, then close with the first arc and actual remaining local row. This preserves outer angular feedback on the marked row, unlike assuming two separately normalized outer likelihoods. The proof does not infer a sign on arbitrarily tiny outer-angle mixed changes.

Finite model and core error gate as in previous two-attachment packet: all actual non-outer edges through l≤12 (control l≤13), all m, true source k duals, compounded primitive pair angular tail separate from C1. Degree24 C1 and finite primitive expansions, exact radial 125/131 Cheb-II over the real degree 237 max, no independence assumption. Directed raw enclosures from outset and rational model normalization at end. All 48 common raw windows overlap. Previously verified central and two-active-leg exact controls agree, including conditional log_s and log_ks with one outer returned to e0. Primary 8.43s and ~94 MB max RSS.

## Directed physical results

- All 111 positive-axis pins, true kss is [−6.160900038435,−6.160898771187]. First log_s is [0.020048663454,0.020048663457]. Common simultaneous axis reversal to 222 reverses log_s/log_ks as exact covariance requires, leaving kss.
- Switch *only* B0 radial sign (311): true kss [−6.160250132971,−6.160248866239], disjoint from all+.
- Independently switch B2 scalar sign (131): log_k change [−1.183999547198,−1.183999413635]; switch instead B3 sign (113): [−1.183999547198,−1.183999413634]. These are independently evaluated actual source placements, not clones. They are changes in the ordinary k score, **not** a resolved change in kss from either distant arm.
- All+ missing conditional first-jet normalization term, if dropped, strictly [−.001098717236,−.001098716623].

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_3ax_data.py "$n" > "native48_orbit_shell_sixth_3ax_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_3ax.cpp -framework Accelerate -o /tmp/c16-sixth-3ax
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-3ax native48_orbit_shell_sixth_3ax_input_125.txt 12 > native48_orbit_shell_sixth_3ax_raw_125.csv 2>native48_orbit_shell_sixth_3ax_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-3ax native48_orbit_shell_sixth_3ax_input_131.txt 13 > native48_orbit_shell_sixth_3ax_raw_131.csv 2>native48_orbit_shell_sixth_3ax_raw_131.log
    python3 native48_orbit_shell_sixth_3ax_exact.py > native48_orbit_shell_sixth_3ax_exact.json

Requires original native hypergraph and oriented source definitions, actual prior loop and half split, interval routines, exact radial helper, two-active-leg receipt. No sample/GPU/upload. Fourth branch has only four physical h6 links and must not inherit the clean 14-link l≤1 bound.
