# Detached-side conditional contact payload for the actual native q hinge

Actual contact y=(3,7,4,5) in the verified detached ten-odd block. Holding the unreleased bridge q=(2,7,4,4) earlier put a literal fixed unary C1=(2,7,4,5) on y. Remove exactly this source-free F7 from the detached payload before the hinge replacement. Keep all three true native marks, the actual two restored ternary auxiliaries, source tuple (7,1,3,+1) at (3,6,5,5), and every other real field. This is a **detached-side** data release for the exact hinge gate, not a claim that the 80th odd sign is decided. Near contact moment payload is not present in prior global 69/79 receipts.

## True theta trace with one actual open contact

The detached graph's two unmarked companion paths (original 4 and 2 physical links) join the two restored even auxiliaries. Fold their **pointwise product as a central kernel**, recoupling its multipoles by the exact Legendre triple Gaunt coefficients with physical (2l+1)(2p+1) weights. The unmarked three-node stem is included as the true scalar branch on the short path because all its exteriors are e0. The remaining physical path contains the true marked odd and the contact. Split it into the actual single C1 y→mark arc and the long complementary arc through one h6 C1, the two original primitive links, shared Gaunt-compound companion kernel, and all original radial fields in the correct order. For fixed contact radius u_y, both arcs share the **same actual anchor** and close over the marked odd. No independently normalized routes.

At the actual marked row, t=n_mark·a (original source direction), the first insertion is A t. Its raw second insertion is Q+T t², rewritten exactly as (Q+T/3)+(2T/3)P2(t). Preserve k duals in all four channels. The two original path multipoles couple through a final exact triple Gaunt ∫P_l(t)P_d(t)P_j(t)dt/2. Funk–Hecke gives the output coefficient multiplying P_j(n_y·a) for arbitrary detached contact orientation. The physical available channels are D0 base (l=0), D1 raw first source (l=1), and S0/S2 two raw seconds (l=0/2). This proves distinct higher-tensor response rather than obtaining s/ss from nonlinear differences in a fitted boundary table.

## Certified endpoint Bernstein payload

For each channel with angular degree l, emit exact finite polynomial integral against radial B_i^(24-l)((u+1)/2), multiply by r^l/(2l+1). The denominator gives the actual angular projection of a conditional profile coefficient: ∫P_l² dΩ=1/(2l+1). Thus counts are 25 base +24 first +25 scalar-second +23 quadrupole-second = **97** endpoint payloads, each with raw k derivative. Their use in the actual hinge frontier sum retains its separate (2l+1) kernel convention, not an extra factor disguised as normalization. Correct raw scale: multiply all value channels by 256^13, and each physical k raw by 256^13*(centered_k−43*value). These are raw complete detached halves after removing the literal F7 at y, not normalized expectations.

Principal 125 Cheb-II/ell9 and independent 131/ell10. Radial exact polynomial max degree including weight, r^l and k ≤249; parity ensures factors r in D1 have their positive partner when projecting. Each original F through degree24; primitive e^uv degree24 and i_l through j=12 with exact positive omitted tails. Companion short-path modes beyond ell9 have squared primitive double-factorial bound <1.620e−16 relative positive value, with two other original C1 links on the long companion only reducing high modes. A conservative 10^7 factor covers amplitude of source/angular projections and k derivatives. In the final two arc contraction any omitted mode coupled to j≤2 implies both actual arc modes ≥8, so the longer arc damps by b_l a_l² (one F and two primitive links), and shorter by b_(l−2) with b_l=2/[2^l(l+1)!(2l+1)!!] and a_l=9/(2l+1)!!. The remaining companion composite, unmarked positive, has |lambda_l|≤lambda0. Compare positive denominator to monopoles using physical F≥lambda0/2, primitive≥lambda0/9, and the product-of-two-companions sensitivity at most (324*81)^2. A 10^18 envelope safely covers their denominator conversion, all raw scores, projections and modes. Resulting angular error in this last closure <1e−16. Exact raw model relative pads to the matching base are 1e−14 (value) and 5.1e−9 (all other raw channels). For l=1,2 payload padding use a degree-elevated positive baseline Bernstein moment and the exact bound r^l≤1. CSV → JSON pads and endpoint conversion are outward rational decimals, not float reformatting of signs.

All 206 raw channel intervals overlap (97 duals + four raw u=0 dual rows + two old-law restoration dual rows). All 24 dipole moments and all 23 quadrupole moments are strictly positive. At anchor exact u_y=0 normalized source coefficients, with their same-law k derivatives:
- s_l1/D0 [0.001450811140,0.001450821341], derivative [.002304892582,.002307606137].
- ss_l0/D0 [−2.331870851239,−2.331870840970], derivative [−2.860223352419,−2.860220560575].
- ss_l2/D0 [9.28828e−7,9.39029e−7], derivative [2.024147e−6,4.737653e−6].

Restore the untouched original F7 at y to independently get the old detached normalized log_kss [−2.860195322442,−2.860192412080], overlapping prior true complete theta estimate. This checks the removed factor's physical identity, sign conventions and normalization, not a substitution for original source-affine endpoint data. Only the near-side original projected contact payload remains for the hinge; no 80th-odd sign calculation was made.

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_detpayload_data.py "$n" > "native48_orbit_shell_sixth_detpayload_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_detpayload.cpp -framework Accelerate -o /tmp/c16-sixth-detpayload
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-detpayload native48_orbit_shell_sixth_detpayload_input_125.txt 9 > native48_orbit_shell_sixth_detpayload_raw_125.csv 2>native48_orbit_shell_sixth_detpayload_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-detpayload native48_orbit_shell_sixth_detpayload_input_131.txt 10 > native48_orbit_shell_sixth_detpayload_raw_131.csv 2>native48_orbit_shell_sixth_detpayload_raw_131.log
    python3 native48_orbit_shell_sixth_detpayload_exact.py > native48_orbit_shell_sixth_detpayload_exact.json

Requires original phase/source graph, verified detached theta and real hinge roster, exact Cheb-II nodes and directed interval primitives. CPU local. No resampling, Git or publishing.
