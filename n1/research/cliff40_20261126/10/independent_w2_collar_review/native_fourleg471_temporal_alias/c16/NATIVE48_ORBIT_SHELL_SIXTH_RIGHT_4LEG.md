# Native right-half four-leg six-jet marginal on a true 40-odd tree

This extends the actual 10-odd right-side corridor of the second 168-block by two fresh native shortest routes attaching the other two real separator legs. The induced graph on 44 vertices (40 integrated odds + 4 physical boundary odds) is an actual connected tree with 43 true C1 pair links, 41 with h=6 and two h=2. There are 171 literal C1 responses and seven actual marks. Every touching C1 and direct source enters with its original sign, phase and pinned other spokes. The other 50 right-half odds stay pinned, and neither the full left nor the nonaxial four-leg law is integrated.

## Branched contraction, not a product of corridors

Root at a literal boundary vertex and compute bottom-up on the verified graph with anchors (5,3,4,3), (5,3,8,3), (13,15,4,3), (13,15,8,3). True shared interior sites are integrated once. Each boundary takes three physical quaternion pins (3/5,0,0,+4/5), (3/5,0,0,−4/5), (−3/5,0,0,+4/5), all collinear. This confines this restricted marginal to m=0; no such assumption is made about general quaternion arguments.

An interior vertex combines incoming Legendre modes using exact product coefficients (2j+1) times the square of the all-zero-m Wigner 3j, with a factorial formula. Keep full value, s and ss jets and all three k duals. A two-child product includes the cross term 2*s_L*s_R. Apply original local p,A t,Q+T t², using the t P_l recurrence. To feed outgoing modes up to L keep intermediate labels through L+2 before local multiplication. Cache by actual descendant boundary masks. Each edge divided by 256 deterministically to avoid overflow, same scale cancels in all derivatives. Per-local k centering adds +106, also removed in log derivatives.

## Directed model and numerical check

Principal 111-point Cheb-II and degree ≤8, control 117 and degree ≤9. Max radial polynomial degree 219, so both rules exactly integrate the finite polynomial. F expansion through p=24, angular errors taken from exact h=6 rational MLR estimate on 41 edges and universal positivity/Rodrigues cap on two h=2 edges. Marker-aware rational six-jet convolution covers 43 projected edges, 161 unmarked local factors and at most seven marked local factors. Largest raw model-error normalized radius <3.855e−7 for kss. All 486 raw intervals overlap; principal roughly 2.4s wall and 35MB max RSS.

All four boundary states at positive-radius +axis: log_kss [−6.160899999057,−6.160898805605], and missing −2 log_s log_ks term [−.001098717589,−.001098716271]. Switching left root radial sign alone yields strictly disjoint log_kss [−6.160250092409,−6.160248901648]. Simultaneously reversing axes flips conditional s and ks, not kss. Full 81-state directed table in exact JSON.

## Separate exact long-range nonfactorization control

Hold boundary legs B1/B2 at e0 (zero imaginary radius), and B0/B3 at scalar 3/5 with orientations ±axis. At s=0 the off-path branches return pure scalar radial messages: all local weights depend only on radial coordinate and the two other pins have zero imaginary radius. The true B0→B3 path has 23 original bonds. The angular dependence of this two-sign partition is A+B sigma0 sigma3, and B is at least the strictly positive ell=1 term (all higher odd modes are nonnegative). No numerical subtraction is used.

On the interior radial slab |u|≤1/2 every r≥4/5, including both oriented endpoints. Rodrigues and F'≥1/8 give λ1≥r_i r_j/12>1/20 for all actual h=2 and h=6 pair kernels. The radial Haar slab mass for each integrated variable is >1/3. F≥1 and original direct exponent lower ≥3^(-200) collectively. The averaged denominator A≤3^1478 by the 1478 original literal primitive exponent envelopes. Therefore strict normalized cross-Walsh B/A>3^(-1718)*20^(-23)>10^(-1000). This deliberately weak existence bound rules out dividing these opposite legs into independent corridor factors. It does not measure long-range coupling, establish a sign for its own kss derivative, or imply the full 90-point law.

## Replay

    for n in 111 117; do
      python3 native48_orbit_shell_sixth_4leg_data.py "$n" > "native48_orbit_shell_sixth_4leg_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_4leg.cpp -o /tmp/c16-sixth-4leg
    /usr/bin/time -l /tmp/c16-sixth-4leg native48_orbit_shell_sixth_4leg_input_111.txt 8 > native48_orbit_shell_sixth_4leg_raw_111.csv 2>native48_orbit_shell_sixth_4leg_raw_111.log
    /usr/bin/time -l /tmp/c16-sixth-4leg native48_orbit_shell_sixth_4leg_input_117.txt 9 > native48_orbit_shell_sixth_4leg_raw_117.csv 2>native48_orbit_shell_sixth_4leg_raw_117.log
    python3 native48_orbit_shell_sixth_4leg_exact.py > native48_orbit_shell_sixth_4leg_exact.json

Dependencies: pinned native hypergraph/source definitions via sixth_sweep, actual half split, prior corridor geom, exact Cheb-II helper and native interval routines. No sampling/GPU/publish.
