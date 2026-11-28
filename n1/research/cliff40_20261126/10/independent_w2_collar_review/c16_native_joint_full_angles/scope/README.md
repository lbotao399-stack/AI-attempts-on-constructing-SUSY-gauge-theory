# C16 true eight-odd left loop, full angular source/p2 release

For the original restricted closed eight-odd left loop at the verified pin real components (+.6,−.6,+.6,−.6), at k=1, s=0:
* **Every unit source axis** n and **every p2 imaginary direction** jointly satisfy ∂_k∂_s² log Z ≤ **−2.183227424110**.
* Over the full p2 continuum, transverse-minus-aligned source response is in **[.088208574391,.092816483471]** with the transverse direction in the p1/p2 plane. Thus original source tilt is physically resolved, not just hidden by a safe bound.
* p3/p4 orientations do not enter this restricted graph beyond their real coordinates. Source alignment is released, p2 angles are released, but the other 66 left odds and original outside are still held. No claim for other pin radials, all 74 left odds, or the full 168.

## Native marked operator and actual noncollinear controls
Write z for p1's imaginary axis. Rotate all imaginary axes around z to put p2 in the xz plane. Allowing n over all directions makes this quotient exact. Unmarked contractions depend on Euclidean quaternion dots, marked pair fields are exactly 5e0+exp(−s n)+x+y, and the fixed p1 marked unary depends on n·p1 alone. Reflection y→−y, n_y→−n_y therefore leaves this restricted partition invariant. At s=0 the same positive partition is independent of n. The true mixed response is scalar plus a symmetric quadratic form in unit n (scalar absorbed into its identity component); its xy and yz entries vanish by this plane reflection. Compute z,x,y,(z+x)/sqrt2 to recover all four degrees of freedom without dropping the nonaxisymmetric source contributions.

coeff.py supplies an orthonormal real harmonic basis through degree3 via exact cartesian sphere moments. Its 70 nonzero coordinate-multiplication entries, for x,y,z matrices, are rational times a checked normalization square root. On the marked x→y C1 the sparse s and ss operators use T=n_x T_x+n_y T_y+n_z T_z and the diagonal F_g/F_gg kernels:
    S = −2(r_x D1 T+r_y T D1);
    SS = g_ss D1+4(r_x² D2 T²+2r_xr_y T D2 T+r_y² T² D2).
This retains m=±1 (first derivative) and m=±2 (second derivative) terms as well as m=0. The closing cut uses l=0,1, all its m, not only m=0. For total source order ≤2 an input |m|>2 cannot reach the fixed p1 boundary: the endpoint marked order consumes at least |m| at cut and each intervening source derivative changes |m| by at most one. Any extra evaluated basis entries vanish in the exact total-order product; no source degree above3 is needed. Use all physical k-duals and p1 source cross terms.

run.cpp computes actual independent two-angle banks with normalized 41 polar ×32 exact radical azimuth nodes at p2=(1,0,0), (3/5,0,4/5), (3/5,0,-4/5). Both 125 and 131 original radial rules overlap all six jets, and at z source/perpendicular p2 also overlap the prior independent noncollinear axis bank. At these three points alone all n were already certified ≤−2.183227805882. These are checks on the later continuous bank, not a grid proof.

## Whole p2 continuum with exact angular polynomial and Bernstein matrix
For each sign σ, parameterize p2's unit imaginary direction by \\(p=(2t,0,σ(1−t²))/(1+t²)\\), t∈[0,1]. This covers both hemispheres modulo the exact common rotation. The p2 arm's retained degree is six; after multiplying each raw six-jet curve by (1+t²)^6 all have degree≤12. This source-free scale cancels from all normalized jets. generator.py expands
    (1+t²)^6 P_j((2t e_x+(1−t²)e_z)/(1+t²)).
It integrates exact monomial sphere moments against P_l(e_z) and the real harmonic at the actual shared h5 midpoint, then emits **1548 nonzero** normalized Bernstein angular slots. Southern hemisphere uses exact reflection parity of P_l and the harmonics, not an independent trial fit. The directed radial implementation produces 13 coefficients ×4 source directions ×6 raw jets for each hemisphere in each of 125/131, with exact same-law loop banks. All 624 independent coefficient intervals overlap. Evaluate the polynomial at t=1 and 1/3: all four source directions and six raw jets overlap the direct two-angle fixtures in both radial orders. t=0 z-direction overlaps the earlier parallel/reverse source-axis bank.

Intersect Z and K across all source directions (independent identities), and add uniform finite raw pad in the (1+t²)^6 scale. For each direction form numerator polynomial
    N = T Z² − K U Z −2 S M Z +2 S² K
where (Z,K,S,M,U,T) are raw (partition,k,s,ks,ss,kss). The shared denominator Z³ has positive coefficients at degree36. Off-diagonal numerator is N_diag−(N_x+N_z)/2. Divide the directed Bernstein coefficients of N_y, N_x±N_off, and N_z±N_off by the common positive denominator. Their maxima give a uniform Gershgorin upper for every n and t, with no cancellation discarded before polynomial composition. Finite northern/southern uppers are −2.184377424110 and −2.184377428962. Pay the self-contained generic omitted closing modes (≤.00115 in physical mixed response, uniformly all source n by original five-mark score bounds) to obtain true upper −2.183227424110. Validity does not require a tighter h6 attenuation prior. No interpolation or small-angle Lipschitz assumption.

## Replay in /tmp/c16-six.pPUqrn
Prior radial banks are ifleft74-loop/raw125.csv, raw131.csv and ifleft74/t41.txt.
    python3 ifleft74-tilt-tensor/generator.py
    python3 ifleft74-tilt-tensor/rewrite.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-tilt-tensor/run.cpp -o ifleft74-tilt-tensor/run
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-tilt-tensor/continuum.cpp -o ifleft74-tilt-tensor/continuum
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      for q in 0 1 2; do
        ifleft74-tilt-tensor/run "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv $q > ifleft74-tilt-tensor/raw$q-$n.csv
      done
      for q in 0 1; do
        ifleft74-tilt-tensor/continuum "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv $q > ifleft74-tilt-tensor/cont$q-$n.csv
      done
    done
    python3 ifleft74-tilt-tensor/verify.py
    python3 ifleft74-tilt-tensor/full_verify.py
One CPU, ~2 seconds per direct bank, ~7–9 seconds per continuum bank. No samples, GPU, or Git.
