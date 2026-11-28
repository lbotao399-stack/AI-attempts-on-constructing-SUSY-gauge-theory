# Native C16 restricted left cycle: wide interacting p2 radial and joint p3/p4 release

For the actual original eight-odd closed loop at k=1,s=0, retaining all five native left marks, this packet certifies
    ∂_k∂_s² log Z ≤ −2.183225383490
simultaneously for **all source axes**, **all p2 imaginary directions**, and **u2∈[−4/5,−5/13]** (width 27/65). p3 and p4 real coordinates are also free in [−1,1] by exact native separability, not because they provide new interacting couplings. The p1 real coordinate stays .6, and other 66 left odds and original outside are held. No result for all left74, full168, or the full orbit.

This widens the interacting p2 radial strip from 1/1200 without a Lipschitz sign estimate. The source response gap transverse-minus-aligned remains strictly positive, between .088207148858 and .092817907976 over the wide strip and all orientations in the plane defined by p1/p2.

## Exact topology, physical radial factor and positive denominator
The actual interacting p2 has one live angle/radial path p2→(5,2,8,3) h6→w→shared e, plus source-free local H2(u,k)=exp(3ku)F(k²(10+6u))F(k²(50+14u))². Keeping H2 outside the raw bank separates an actual nonconstant factor; it is restored through product rule in forward raw controls and physical denominator. It cancels from kss of log Z exactly, not from raw thermal or normalizer slots. p3,p4 have no live shared factors in this restricted cut; their original factor per pin is exp(3ku)F(k²(50+14u))^4, with strictly positive raw factor, arbitrary real coordinate u∈[-1,1], and no source dependence. Same actual factors, not reassigned from p2.

At k=1 the primitive live p2 variation can be exactly exposed by retaining its one even C1 integration variable; the raw law then changes by exp(<Δp2,q_even>). For same p2 axes and p3/p4 radials, Z(u2)/Z(−.6) ≥ exp[−(41/6+5/3)|u2+.6|] ≥ exp(−119/65)>4/25. Here the local log derivative bound 41/6 follows from Haar R(g)≤1/(2sqrt(g)); the q2 coordinate derivative is ≤5/3 because sqrt(1−u²)≥3/5 on the full interval. For p3/p4 free against the original values .6,−.6, the local factors are monotone in u. The sum of worst lower shifts is 2, with log profile slope≤23/3, so the **full raw** ratio relative to a fixed original radial quartet is >4/125000000. Both exp bounds are certified by positive rational series in finish.py. The sign proof uses positive denominator coefficients separately; this triangle proof checks retention of actual local factors and physical normalizer.

## Reverse contraction preserving the actual shared junction
Use original finite angular geometry and existing four-h6 true closing banks (modes 0 and 1 with generic tail paid later). Reverse through the accepted cycle once: contract both marked pair jets and the fixed marked unary into a six-component dual on x/e. Then multiply by original p1 arm A_l(e), shared h5 radial score, and exact angular junction weights; continue through the true e→w primitive to a dual bank on w. This is algebraic transposition of each linear six-jet contraction, not a reversed path probability or pointwise normalized conditional product. Every mark and k-dual remains. It isolates p2 in one genuine endpoint h6 kernel under the same law.

Use rational radial parameter r∈[1/3,2/3] with u=(r²−1)/(1+r²), imaginary norm=2r/(1+r²). For fixed w real h and polar τ, the h6 squared field is G/D where
    D=1+r²,
    G=(38+12h)D+(12+2h)(r²−1)+4 sqrt(1−h²)τ r.
Both G,D have positive degree-two Bernstein coefficients on this interval. The degree24 positive F expansion after clearing D^24 yields degree48 Bernstein parameters via Horner. Differentiate every F term in k by factor 2j, as on original physical kernel. Native Gaussian angular projection provides each l=0..6 h6 coefficient on w and parameter. The old full angular/source certified construction already supplies degree12 Bernstein parameters for either p2 hemisphere, with scale (1+t²)^6, actual shared angular moments and full four source directions. Contract the live radial and angular coefficient banks via one dual (not paired independent radial/angle fits).

## Uniform sign and independent physical replays
Two 125/131 radial rules overlap every 49×13×4×6 coefficient per hemisphere. The independent old forward bank at u2=−.6, perpendicular p2 and all four tensor source axes overlaps all six raw slots after restoring H2 and both known denominator scales. New **independent forward** native endpoint runs at u2=−4/5 and −5/13 with perpendicular p2 and all four directions also overlap—125 and 131, comparing all slots to reverse bivariate output. Raw partition ratios at endpoints to same prior center are [0.290885258555,0.290885278560] and [3.711298599201,3.711298619260]; this is material dependence of the physical live p2 plus its local factors, not reusing a pinned radial bank under another name.

For each of the four spherical source direction probes, form
    N = T Z² − K U Z −2 S M Z +2 S² K
with raw six jets (Z,K,S,M,U,T), common denominator Z³. The uniform directed raw pad compensates finite remainder at the exact positive radial and angular scales. Multiply through directed bivariate Bernstein coefficients (degree144×36), all denominator coefficients strictly positive. Exact xz reflection in the rotated p1/p2 plane sets xy and yz off diagonal to 0. Reconstruct zx from diagonal source probe minus half x and z. Gershgorin row sums bounded using coefficient ratios on the entire two-dimensional parameter rectangle, not checkered fixed charts. Finite northern/southern uppers −2.184375383490 and −2.184375387131. Add actual uniform generic closing-mode error ≤.00115 valid from original five-source and thermal bounds; off-axis or radial movement does not change those envelopes. Result as above. Does not use the small radial perturbation sign proof.

## Replay
From /tmp/c16-six.pPUqrn with prior ifleft74-loop native radial banks and ifleft74-tilt-tensor coefficients:
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-p2bivar/run.cpp -o ifleft74-p2bivar/run
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-p2bivar/gate.cpp -o ifleft74-p2bivar/gate
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-p2bivar/end.cpp -o ifleft74-p2bivar/end
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      for q in 0 1; do
        ifleft74-p2bivar/run "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv $q > ifleft74-p2bivar/raw$q-$n.csv
      done
      for sign in -1 1; do
        ifleft74-p2bivar/end "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv 0 $sign > ifleft74-p2bivar/end$sign-$n.csv
      done
    done
    python3 ifleft74-p2bivar/prepare.py
    for q in 0 1; do
      ifleft74-p2bivar/gate ifleft74-p2bivar/gate$q.txt > ifleft74-p2bivar/gate$q.log
    done
    python3 ifleft74-p2bivar/finish.py
Actual cost ~3–4s per large bank and <1s per gate, one CPU. No samples, GPU, Git or publish.
