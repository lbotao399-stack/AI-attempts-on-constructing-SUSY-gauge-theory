# First complete native 20-edge loop, actual four central-quaternion boundaries

This advances the verified 41-odd partial right half to 43 by releasing the exact original pair q=(3,6,5,1),(3,6,7,1). The only cycle is the actual smallest 20-edge expanded native cycle previously found. Restore every original affected C1 and all seven actual source marks (181 C1 total). Using the existing reintroduced even auxiliary (5,8,6,3), nine cycle pairs can be integrated as exact original C1 F kernels, so the working loop has 11 vertices/edges: nine true F and two actual unmarked primitive exp bonds. Reintroduced auxiliary's already released third neighbor stays intact. Forty-seven other right-half odds still pinned.

## Fixed boundary response and genuine closure

Use the same four real separator sites as the prior right-half work, with 16 actual central-quaternion sign pins +/-e0, not the earlier nonzero-radius 81 grid. At fixed +/-e0 all base angular orientation weights are SO3 scalars in the off-loop branches. Independently derive literal marked support: all seven marks occur in the branch reaching one loop odd (5,7,4,3), none on ring terms or other branches. Each branch contracts exact scalar value, rank-one first source and angularly averaged raw second, together with k duals. At every merge include exact linear covariance term. At the one marked attachment a single second source tensor's traceless part drops only after the closed SO3 trace; all rank-one cross products within the branch have already been included. This proves exact global s=sk=0 without independently discarding source terms. The loop remains truly periodic.

Then for each ell the true radial loop matrix trace uses (2ell+1) multiplicity and one marked second-insertion row. The old comparison is the same full original candidate law with only the two new odds exactly pinned to e0; it is not an old affected-product receipt with different constants. In the old case ell>0 vanishes because e0 has zero radius. Both arms use the same field signs, analytic kernels, marks, centering, and raw multiplicative scale. Principal degree≤3 with 125 exact Cheb-II points; independent degree≤4 and 131. Max checked radial degree 222. All 320 common raw channel intervals across both arms/modes overlap. Main CPU a few seconds and <20MB.

## Bounded angular feedback

An omitted mode ell has relative product bounded by b_ell^9 a_ell^2, where b_ell=2/[2^ell(ell+1)!(2ell+1)!!] is the universal positive C1 F estimate and a_ell=9/(2ell+1)!! bounds each actual primitive bond. Multiply by (2ell+1) trace degeneracy and by at most two for the entire ell≥4 geometric tail. This gives certified relative value tail <3.923e−57; multiply by conservative derivative factor 10^12 for all raw source-score channels. This bound follows from physical mode propagation over all 11 ring edges, not from cutting and replacing one by an unconditional marginal. Original polynomial errors are separate marker-aware Taylor product enclosures with only seven potentially marked factors. For winding ratio coefficient-wise checks, at ell=1 factor out the radial product; the finite C1 ℓ1 coefficient truncation is bounded relative to the strictly positive first term c1 x/3 by 8 times the F' series absolute tail after removing x. At ell=0 the positive constant term is 1. Primitive i0/i1 and direct exp similarly have positive series tail bounds after removing the radial factor at ℓ1. A 1e−10 relative ratio pad dominates the accumulated finite-domain value model error. Matrix multiply in outward interval midpoint-radius with nonnegative absolute GEMM error majorant 1e−12; no outcome is extracted by cancellation of wound and unwound partitions.

For all +e0, exact true normalized outputs:
- Z_new / Z_both_pinned in [0.001934350140,0.001934350141] (partition ratio, not a probability).
- Increment in log_k [−3.185503422254,−3.185503299290]. All 16 physical pin masks give strict negative increment, no extrapolation.
- New log_kss [−6.161387050050,−6.161386070781]. Increment [−9.80176e−7,+9.80095e−7], still unsigned.
- Positive physically wound mode Z_ell=1/Z_ell=0 [3.416349784612089e−18,3.416349785454895e−18], not a zero-mode stand-in.

Prior nonzero-radius axis-collinear four pins do not preserve scalar multiplication on the entire ring. Extension to their 81 states could exploit common fixed-axis m conservation with generalized Legendre/Gaunt transitions in ell at four actual attachment rows. No such mode-mixing contraction is claimed here.

## Replay (Mac CPU, no sampling/upload)

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_loop_data.py "$n" > "native48_orbit_shell_sixth_loop_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_loop.cpp -framework Accelerate -o /tmp/c16-sixth-loop
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-loop native48_orbit_shell_sixth_loop_input_125.txt 3 16 > native48_orbit_shell_sixth_loop_raw_125.csv 2>native48_orbit_shell_sixth_loop_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-loop native48_orbit_shell_sixth_loop_input_131.txt 4 16 > native48_orbit_shell_sixth_loop_raw_131.csv 2>native48_orbit_shell_sixth_loop_raw_131.log
    python3 native48_orbit_shell_sixth_loop_exact.py > native48_orbit_shell_sixth_loop_exact.json

Original topology and native oriented source definitions, 41-odd release geometry and proved physical cycles outputs, exact Cheb-II helper and original interval arbitrary sign routines are needed.
