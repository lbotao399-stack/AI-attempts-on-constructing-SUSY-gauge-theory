# Actual 9-neutral and 10-marked detached Haar releases: 69→78 and 69→79

Same physical right-side restricted law and previous 69-odd source-free distal certificate at the original 81 axial pins. The remaining 21 odds are connected while all are considered, but exactly ten have no edge to active 69 via any original C1. Old/new C1 factor sets are exactly disjoint for these ten; none of the ten touches the explicitly restored even ring auxiliary. Holding the other eleven interface odds at original e0 makes the ten-variable law a genuinely separate conditional factor. No independence asserted when one of those gluing interface coordinates is released.

Nine of these odds form one actual connected source-free component affecting 33 literal C1 factors. They may be Haar-released all at once (new total 78) while keeping the tenth marked hook fixed. This changes only a positive k-dependent scalar, so mixed log_kss remains **exactly unchanged**, not small by approximation. The three source phases in C1=(3,5,5,5) are not in those 33 factors and not reassigned. The tenth odd q=(3,6,5,5) touches this previously detached marked factor. Releasing all ten together is an independently contracted actual 36-C1 detached subsystem. All three original phase/sign identities are in the geometry.

## Actual two-cycle theta contraction

Reintroduce the two true ternary C1 even auxiliaries (3,6,6,5) and (3,8,6,5). Their expanded connecting paths have 4,4,2 physical links (type sequences primitive,F6,F6,primitive; same; primitive,primitive). There is an actual three-link unmarked side stem attached to the shorter path. No conversion of the two physical cycles into independent line fits. Reduce the literal stem by scalar radial transfer (all external axis pins e0). Local field coefficients from native signed spokes, including actual marked unary at (3,6,5,5) with tuple (h,d,e,b)=(7,1,3,1), are derived again from source.

The complete detached graph has no noncentral external direction. All seven prior near marks are in the *other* factor. In the detached subsystem, all three new marks occupy one literal unary C1 factor and the first derivative averages to zero by actual global SO3; to close the second raw insertion, retain its unique scalar angular projection, including all three source cross terms. Its non-scalar part integrates to zero only after the full graph isotropic trace. Use positive radial function and k dual at each original local region and the one exact ss scalar insertion on the first path. Centered score offset +43 cancels normalized mixed derivative.

Each path's angular modes are conditional continuous radial kernels. Recombine the three through the exact triple Legendre overlap (all-zero-m Wigner 3j square and full (2l+1) degeneracies), and use both radial endpoint weights exactly once. This is physically the exact theta graph and not a product of individually normalized paths. The six real primitive edges use positive exp/Bessel coefficients with explicit finite tails. Each path has at least two modal primitive links in sequence; its omitted l≥10 coefficient has squared double-factorial decay relative to original positive path. Two longer paths also have two C1 ratios, so their tails remain smaller even after the extra pointwise positivity conversion. Signed ss and k derivatives bounded by same source-envelope insertion against positive base. Include finite positive Taylor errors and both smaller angular tails in the exact six-jet arithmetic. Exact radial degree bound ≤249, 125/ell9 principal vs131/ell10 independent. All eight raw (Z,k,ss,kss) plus pinned-factor channels agree. Main CPU ~1.25s/40.6MB.

## Two baseline conventions, kept separate

- Absolutely evaluated whole detached 10-odd Haar block contributes log_kss in [−2.860195264401,−2.860192470114].
- Same physical marked factor with q fixed to e0, not dropped from the graph: [−2.852415222146,−2.852415125835]. All other detached factors are source-free in this all-pinned comparison. Exact release-minus-this-matched-fixed-term is strictly negative [−.007780138566,−.007777247968].
- Earlier restricted 69 *active* law did not count this fixed-only marked field from the detached branch at all. Appending the entire active detached factor, rather than subtracting a never-counted fixed term, yields actual 79-odd active envelope [−12.889162207824,−5.151715239444] across original 81 anchors, ten active phase marks. If reporting the effect relative to a convention that already counted the same fixed-only three marks, use only the release contrast above. Neither convention duplicates prior raw anchors.

## Why the remaining 11 cannot be silently released as neutral scalars

All eleven interface odds themselves add no further native phases, but they can couple the existing detached marked and near marked subsystems. Checked strict example: q=(2,7,4,4) has exactly one old-near active neighbor (1,7,4,3) and one detached active neighbor (3,7,4,5), using actual C1=(1,7,4,4) and (2,7,4,5), each all positive clean h6. With the other interface coordinates still e0, integrating this one q yields a genuinely orientation-dependent two-edge effective pair. At either boundary radius 4/5, radial slab |u_q|≤1/2 has Haar measure >1/3 and r_q≥4/5, so each λ1≥4/75 via F'≥1/8. Local lower from source-free F≥1 and direct exp≥3^(-8), while the corresponding scalar normalizer bounded by the two F8 pair projections, two fixed private F8 and direct absolute score. Exact positive ratio λ1_eff/λ0_eff > (4/75)^2 3^(-49) > 1e−27. This tiny strict lower rules out **exact** product factorization through this actual interface; it is not a sign or useful size upper bound for the full-right mixed derivative. No 90-odd result claimed.

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_detached_data.py "$n" > "native48_orbit_shell_sixth_detached_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_detached.cpp -framework Accelerate -o /tmp/c16-sixth-detached
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-detached native48_orbit_shell_sixth_detached_input_125.txt 9 > native48_orbit_shell_sixth_detached_raw_125.csv 2>native48_orbit_shell_sixth_detached_raw_125.log
    VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l /tmp/c16-sixth-detached native48_orbit_shell_sixth_detached_input_131.txt 10 > native48_orbit_shell_sixth_detached_raw_131.csv 2>native48_orbit_shell_sixth_detached_raw_131.log
    python3 native48_orbit_shell_sixth_detached_exact.py > native48_orbit_shell_sixth_detached_exact.json

Input is the actual native graph/phase/C1 definitions, true RE69 geometry/receipt, real cycle geometry/node helper and prior interval primitives. CPU only; no sampling, Git or publication.
