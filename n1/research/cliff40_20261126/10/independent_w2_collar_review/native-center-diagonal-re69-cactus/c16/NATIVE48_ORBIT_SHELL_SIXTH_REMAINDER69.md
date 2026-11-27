# Joint 26-odd distal Haar release certified through two genuine six-link pipes

Scope: same true native 20-edge right-side loop and same four actual boundary quaternion pins per each of the 81 original axial anchors. The earlier 43-odd law leaves two connected right-side components, 26 source-free and 21 source-bearing. This packet **jointly Haar-releases the entire actual 26-odd component**, including all 82 new native C1 fields and their original unknown internal couplings. The 21-component remains pinned. The new 69-odd restricted mixed signed response is certified by a theorem, not by a guessed distal likelihood or a re-run of old anchors. No absolute partition or full 90-odd claim.

## Real source and boundary cut

The source-free component contains (0,11,4,4) and touches precisely six old odd sites: (1,11,4,3), (1,11,8,3), (13,11,4,3), (13,11,8,3), (15,11,4,1), (15,11,8,1). In both existing clean outer arms the earliest contact is exactly six native h6 links from the loop, at (1,11,4,3)/(1,11,8,3). Every original C1 factor incident to a newly released or an old distal arm odd is verified source-free, and no fresh odd touches the explicitly restored even ring auxiliary. The near ring, inner clean pipes and marked row remain the same actual law. The old distal degrees are allowed their true couplings; the new distal weight is the original Haar integral over all 26 new odds and includes all literal new signs. This is a genuine two-pipe selector cut; not independent per-region marginal fits.

## Positive continuous Bernstein transfer, not a radial sampling grid

For a clean six-link pipe with endpoint radial coordinates x,y in [0,1] via u=2x−1, v=2y−1, the base h6 scalar monopole has squared norm g0=16+20(x+y)+8xy. The even Legendre moments in its finite expansion F through p=24 use q^(2d)=64^d x^d(1−x)^d y^d(1−y)^d and exact moment 1/(2d+1). All monomials admit their exact degree24 Bernstein positive coefficients; use binomial conversion, no numerical interpolation. Each pair of degree24 Bernstein basis vectors is integrated at the five actual interior sites with their original unmarked direct and C1 local fields and k duals. Maximum effective radial degree incl. k remains ≤249, so 125 Cheb-II nodes exactly integrate the finite polynomial. Independent 131-node re-evaluation. Matrix composition yields positive 25×25 continuous whole-pipe monopole coefficient array C and its directed k dual.

Use separated rank-one radial model S_ij=C_i0*C_0j/C_00 (not a fitted SVD). Independently outwards bound all 625 signed coefficient discrepancies before using positivity of basis. Each pipe and each rule yields max |C_ij−S_ij|/S_ij<2.4e−12, max |∂_k(C_ij−S_ij)|/S_ij<9.5e−10, max original coefficient |C'_ij/C_ij|<165. Since all Bernstein weights are nonnegative, these give uniform continuous (x,y) value and raw derivative tails. Rank-one radial model's derivative score ≤495 and distal B(v) score ≤330 via positive coefficient quotient. Exact positive-series F/direct polynomial errors transported separately, not an unproved coefficient tail assumption.

Actual arbitrary endpoint orientations are also covered. The multiplicative h6 modal amplitude a_l=b_l*improve(l) (exact native radial MLR upper) propagates over all six links, giving whole pipe omitting l≥1 relative value <1.283e−6, including true l=1 foremost term. k derivatives replace one modal ratio by (16+2l) times, plus bounded actual local score. Then quotient with the positive radial model gives whole uniform ratio |K/(A(u)B(v))−1|<1.283e−6 and |∂_k(K/(AB))|<.001431. Modes are not abruptly set to zero before allowing arbitrary endpoint angle; this is uniform over all u,v and true physical quaternions.

## Arbitrarily coupled distal Haar law and same-law mark transport

For either old pinned or new released region, combine all true remaining source-free fields into a positive joint distal measure ν(k,dv1,dv2) at the two pipe endpoints. Normalize each independently with its own positive T(k)=∫B(v1)B(v2)ν, which has no s dependence. Its conditional k score envelope is ≤4000 (literal enlarged C1/direct count plus two B scores). Under this **single coupled normalized distal law** average the two physical ratios K_i/(A_iB_i). No independence assumed. The resulting near multiplier R satisfies |R−1|≤a=(1+eps)^2−1 and |R'|≤b=2 epsk(1+eps)+2*4000*a, with the second term accounting for covariance with changing exact distal weights. This holds equally under true Haar without estimating its unknown normalization.

Consequently new vs old source-dependent partition after removing only the source-free scalar T_new/T_old is given by multiplying the old literal law by R_new/R_old. Bounds on this multiplier and derivative are 2a/(1−a)<5.131e−6 and 2b(1+a)/(1−a)^2<.046765. Derivative enumeration for old law (including the artificial centered +121 k score) gives E=1689; mark and mixed first score bound M=7. Relative raw six-jet errors are propagated in true common law by the Leibniz product derivative formulas, especially original raw Kss error ≤3.104641 times old Z. Avoid incorrect use of small value error alone to conclude derivative robustness. Finish with all original directed raw interval normalization, retaining s/ks terms at fixed boundary. The artificial T ratio is source-free and cancels identically in mixed log_kss.

Across the exact original 81 pin alphabet, the **new 69-odd law** has strict mixed log_kss envelope [−10.028966943423,−2.291522769330]. At all+ it lies in [−10.027911224252,−2.293877557394]. These are interval transports for 81 pre-existing anchors, not 81 newly contracted systems. Absolute Z and absolute log_k of the new 69-odd law are intentionally not claimed. The source-bearing other 21 odd component is out of this certificate.

## Replay on Mac CPU

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_remainder_data.py "$n" > "native48_orbit_shell_sixth_remainder_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_remainder.cpp -o /tmp/c16-sixth-remainder
    for n in 125 131; do
      /usr/bin/time -l /tmp/c16-sixth-remainder "native48_orbit_shell_sixth_remainder_input_$n.txt" > "native48_orbit_shell_sixth_remainder_raw_$n.csv" 2>"native48_orbit_shell_sixth_remainder_raw_$n.log"
    done
    python3 native48_orbit_shell_sixth_remainder_exact.py > native48_orbit_shell_sixth_remainder_exact.json

Dependencies: pinned native phase/source geometry, exact genuine current loop roster and nodes, half-split positive h6 helper, prior axial81 receipt and original raw CSV, existing interval primitives. No large solve, no resampling, no GPU/Git.
