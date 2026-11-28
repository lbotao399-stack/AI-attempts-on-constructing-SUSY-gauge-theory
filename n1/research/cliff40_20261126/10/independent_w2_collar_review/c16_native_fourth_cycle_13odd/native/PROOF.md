# C16 unique one-odd fourth-cycle closure

Free real left odd z=(7,4,7,5) on former 12-odd native graph. Exact original incidence enumeration shows it is the only one-odd extension increasing the cycle rank from 3 to 4. It enlarges actual even (7,4,6,5) to rank-three h5 touching (c,d,z) and connects z back to g=(7,3,8,5) through native (7,4,8,5) h6. Other side t–V_b retained, with real common g. Both t/z odd profiles are exp(3ku)F7³; g loses one former F7 and becomes exp(2ku)F7³. Five phases unchanged; 61 other left odds and outside held. Raw score cap 548=8*62+52. No full left or full physical 168 sign.

## Shared radial and anchor verification

For g0 retained, low angular branch t uses H6(g,t), exp(3kt)F7³, and terminal primitive t–V. On each original side build the branch's exact conditional H'_l(g) through the real cleared h5 then branch H6. The two branches are equal as conditional arrays but integrated with the same g. Gaunt products M0=A0²+3A1²+5A2², M1=2A0A1+4A1A2 occur BEFORE summation over g radial. g carries actual upstream monopole from p2 via f and H6, together with original F7³ profile. 145/151 comparison (central a=c=0, both endpoint rules) finds weighted second moment/mean² in [1.021711220051,1.021711240070], rejecting independent averaging. Physical canonical perpendicular all-source finite upper -2.184306864308, true -1.630495947339; all 24 source jets overlap. Every radial degree after parity is <2*145 (conservative <=268 as in three-cycle cells; g alone ≤264). Same shape bound a_l factorial holds for each conditional H'_l(g), since primitive t/V and intermediate coupling remain positive axial weights at fixed g. The paired-inner angular mixture remains uniform after g integration. True coefficient thermal cap 350+4(l+i+j) counts both h5 profiles, two new t/z conditioning factors and actual upstream f/g. Propagate original generic closure tail with total E=548: mixed loss .060555749784.

## Joint angular law, no independent-arm approximation

Condition on g0, radial values of both explicit V_b/V_d, actual three exterior angle choices on p2,V_b,V_d. Let U denote p2→f→g two true h6 transfers, B denote g→t→V (one h6, t profile, one primitive), and the identical other arm C=g→z→V_d. Dividing only positive monopoles gives centered angular expansions P,Q,R on unit g sphere with known positive harmonic coefficient magnitudes. Angular integral is
    E[(1+P)(1+Q)(1+R)] = 1 + E(PQ)+E(PR)+E(QR)+E(PQR).
Single-mode sums vanish exactly. The pair product after Haar angular integration contracts only matching Legendre degree l, with amplitude product divided by (2l+1) and remaining pair-axis P_l. Triple uses sup |P| times weighted L² on Q/R, differentiating each slot individually and using Cauchy. No assumption of independent physical p2, V_b, V_d angles. Modes l≥2 use factorial attenuation, actual previous a2=.0009452. For U, any mode has score ≤40+4l, B ≤39+3l; thus high normalized k costs 80+4l and 78+3l respectively.

The improved actual mode-1 ratios use directed finite Bernstein tensors: U degree(48,24) in p2 chart/g0, B degree(24,72) in g0/V0. Original H_l mode integral is polynomial in h6 affine g and radial square powers after external r^l is factored. Explicit binomial parity moment is 1/(m+l+1) for m=l mod2, l=0,1. The primitive's positive Bessel/exp representation is the exact finite-chart approach previously guarded for the third cycle. Restore true external radial factors using directed de Casteljau on 16 g panels with 8 secondary-axis subcells. Two radial rules overlap every ratio input, and a separate physical moment chain checks 72 raw value/k components at native exact boundaries. Coarser global worst-case mode ratios alone would cost .7495, failing wide. Same-g conditional maxima and exact mode pair division pay .493255167185 after localization; selected worst actual g panel 6 (zero based). Relative angular drift .000098533504, k drift .000353781221; true same-law normalization and signed source caps unchanged except centered E=308 with both V explicit. At canonical u2 center no broad radial profile variation cost.

## Broad radial profile

Freeze the reference extra path only at u2=-.6, while original old p2→w→e still varies on wide chart. Restore true upstream positive monopole U0(u,g) via the original cross ratio U(u,g)U(u*,0)/(U(u,0)U(u*,g)). The source-free scalar U(u,0)/U(u*,0) cancels from mixed log. Use same positive degree tensor, constant thermal center to bound derivative and rational same-law covariance to transport: value cap .000009994249, k cap .000562736099, mixed cost .053712512091 across all g0 and actual wide u2. Independent actual old/reference jets are not compared without restoring appropriate source-free factors. The broad physical result is in product/ if finalized. No false promotion to full orbit.

## Replay
From the portable source archive root:
    D=ifleft74-cycle4
    python3 $D/scout.py
    python3 $D/make.py
    for x in radial poly0 poly1 direct; do
      clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/$x.cpp -framework Accelerate -o $D/$x
    done
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/local.cpp -o $D/local
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      $D/radial "$f" > $D/all$n.csv
      grep '^bank' $D/all$n.csv > $D/raw$n.csv
      ifleft74-cycle3/join "$f" ifleft74/t41.txt $D/raw$n.csv 0 1 > $D/join$n.csv
      for l in 0 1; do $D/poly$l "$f" ifleft74/t41.txt > $D/poly$l-$n.csv; done
    done
    $D/local $D/poly0-145.csv $D/poly0-151.csv $D/poly1-145.csv $D/poly1-151.csv > $D/local.csv
    $D/direct native48_orbit_shell_sixth_4ax_input_145.txt > $D/direct.csv
    python3 $D/direct-check.py
    python3 $D/budget.py > $D/budget.json
    python3 $D/check.py > $D/verified.json
No Git, GPU, sampling, or scores.
