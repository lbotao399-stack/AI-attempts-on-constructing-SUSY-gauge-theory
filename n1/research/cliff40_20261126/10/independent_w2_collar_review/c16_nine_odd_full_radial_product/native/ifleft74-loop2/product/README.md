# Native C16 double cycle: full selected interacting radial product

For the actual nine-odd left cut with two loops, original five marked phases, 65 other left odds and exterior held, at (k,s)=(1,0), the true mixed derivative is **at most -0.593714716876** uniformly over:
- u1 in [-3/5,3/5], and independently u2 in [-4/5,-5/13];
- all p2 imaginary directions and all common source directions;
- independent u3/u4 spectator radials, continuing exact separability on this restricted cut.

This fills the entire previously outstanding selected radial product, not only three strips or a fixed p2 axis. It is not full left74, posterior integration over the shared interfaces, or the 168-odd exit criterion.

## Fused actual e→w route

The p1 side retains both original arms on its actual shared p1, including the marked h6 and the fixed p1 marked unary. At each e radial node, compute a true degree48 p1 arm and the opposite degree48 p1 source/thermal wave. Fuse just the **70 distinct** incident harmonic pair products before any p2 coefficients are contracted. The 1548 sparse Gaunt rows route these true degree96 marked waves into 13 oriented angular Bernstein channels and seven physical p2 modes. Separately sum each original p2 degree48 h6 radial wave into the e channel via the one original primitive e–w link and w profile. The effective width 7*n is 1015 or 1057. One rectangular GEMM per source value and two per thermal dual now contract the e/channel pair simultaneously into all 49 p2 radial slots, rather than recursing the marked p1 wave for each p2 coefficient. Nonnegative absolute/radius GEMMs pay double basic dot rounding (<1e-12 allowance at length <=1200) and interval multiplication uncertainty; all result components finite. Install the p1 marked unary last, giving degree **(144,48,12)** and 369460 jet rows (6 components each, 4 tensor-source directions included in row count).

These raw jets remove only the original source-free p1/p2 local factors and positive separable denominator polynomials. Spectators' exact factors remain. Opposite hemisphere uses exact degree12 reciprocity t^12 P(1/t) per radial/source component (imaginary x unchanged, z reflected); not a numeric fit. Both raw quadrature orders and both hemisphere sign gates ran independently. 2,216,760 raw component intervals overlap. Three directed independent marginal cross checks restore appropriate exact F/exp factors and identify **all** 75,816 native raw components at old u1=-.6, old u1=+.6 and old u2=-.6, not just a final ratio.

## Exact covariance panel gate instead of cubic 3D convolutions

Use the six outward Bernstein jets (Z,K,S,M,U,T). Within each local panel, compare all source directions with common positive coefficient Z and common K. Partition positivity gives exact mixing weights lambda_i = B_i Z_i / Z. Normalize each coefficient by its own positive Z and call remaining ratios (b,a,m,c,t)=(K,S,M,U,T)/Z. Thermal/source shifts are exact multiplication by exp(-b* k - a* s) with panel-constant b*,a*, preserving J; these center ranges. For normalized coefficient response J_i=t_i-b_i c_i-2 a_i m_i+2a_i² b_i, the exact mixture discrepancy is
    J - E J_i = Cov(b,c)+2 Cov(a,m)-2 Cov(a²,b)-2 Var(a) E b .
Use Cauchy and half ranges of the centered b,a,m,c, the actual a² range, and absolute b range. Their outward bound is uniform for all positive lambda on the panel. Recover the physical source matrix by reflection symmetry and the four actual axes, including directed error on the offdiagonal entry; Gershgorin bounds each coefficient tensor before the positive mixture. The control --selftest deliberately constructs two coefficient responses J_i<0 whose equal mixture is +.75: the gate refuses them (upper 2.75), so convexity of J is not assumed.

Directed de Casteljau splits **only p1**, at normalized p1-chart fractions 1/4 and 1/2. Every resulting panel retains the entire product of p2 radial/angle support. Both hemispheres on both orders close in these same three panels. Worst finite upper is -0.638404716876757..., plus exact old double-cycle angular payment 0.04469 (not old single-cycle tail). Physical normalization remains positive: relative to canonical perpendicular .6/-.6 with same spectator radials, changing p1, then p2 direction, then p2 radial costs at most exp(49/5), exp(8/5), exp(119/65), respectively. These cost bounds are unchanged by the source-free new loop, because the changed literal pins and physical incident factors are unchanged; triangle estimates hold before integration. => raw Z ratio >1/625000, in addition to coefficientwise positivity used by the panel gate.

## Replay
Use actual native two-cycle 145/151 banks in parent README, previous continuum independent endpoints, and gaps independent angular × first radial marginals. From /tmp/c16-six.pPUqrn:
    D=ifleft74-loop2/product
    python3 $D/make.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/run.cpp -framework Accelerate -o $D/run
    for f in panel cross; do
      clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/$f.cpp -o $D/$f
    done
    $D/panel --selftest
    python3 $D/den.py > $D/den.txt
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      $D/run native48_orbit_shell_sixth_4ax_input_$n.txt ifleft74/t41.txt ifleft74-loop2/raw$n.csv > $D/a$n.csv
    done
    $D/cross $D/a145.csv $D/a151.csv > $D/cross.csv 2> $D/cross-shared.log
    python3 $D/cross.py > $D/cross.log
    for s in 0 1; do
      $D/panel $D/a145.csv $D/den.txt $s 3 > $D/gate$s.log
      $D/panel $D/a151.csv $D/den.txt $s 3 > $D/gate151-$s.log
    done
    python3 $D/finish.py > $D/verified.json
Local CPU only; each full raw tensor CSV ~128 MiB and each fused runner holds bounded RAM. No sampling, GPU, Git or scores.
