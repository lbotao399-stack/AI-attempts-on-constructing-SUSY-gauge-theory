# Native C16 8-odd loop: continuous noncollinear p2 tilt

This is the existing genuine, source-bearing **closed eight-odd left loop** with 66 other left odds and all original outside held, not an unconnected auxiliary integral. Keep source axis n along the imaginary axis of p1. Pin radials stay on the original verified quartet (+.6,−.6,+.6,−.6). The imaginary axis of p2 may now be **arbitrary**, including true perpendicular and all intermediate noncollinear configurations. On the whole continuous cosine domain ξ∈[−1,1], the genuine mixed derivative satisfies
    −2.276047931124 ≤ ∂_k∂_s² log Z ≤ −2.273743475384
at k=1, s=0. This conservative version uses the self-contained generic closing-mode bound, not a sharper inherited right-side h6 estimate. With the validated sharper h6 modulus the interval is [−2.274899111124,−2.274892295384]. No claim for a tilted source n, other radials, all left74, or full168.

## Why the one-arm projection is exact
The sole non-axisymmetric appearance of pin p2 in the live geometry is its original unmarked p2→w→e arm. All other factors, including the original five s-dependent phase marks and both closing-path banks, are invariant under common rotations of all currently integrated spin imaginary parts around n. Source phases exp(sn) commute with this rotation. Therefore the integral only sees the m=0 azimuth average of this p2 arm on its shared junction e, not a free average of all pin angles. By the addition theorem its degree-l factor is exactly
    (2l+1) B_l(e_rad) P_l(ξ) P_l(n·e_hat).
The inherited sparse marked operators and Gaunt slots of the closed loop then still apply. This fact holds across s and k, so every raw jet inherits a degree-6 polynomial in ξ after the original side-arm cutoff. Compute seven separate native coefficient rows of six raw jets by isolating each B_l contribution; this is a parameterized actual contraction, not interpolation from repeated fixed charts. Independent radial rules 125 and 131 overlap in all 42 raw coefficient compartments.

At ξ=0 we also run the actual two-angle construction, without the one-arm addition theorem. For each 41-point polar t of e, compute the original off-axis p2 dot as sqrt(1−t²) cos(phi). Average eight first-kind Chebyshev azimuth nodes given by exact nested radicals ±cos(jπ/16), j=1,3,5,7. The finite p2-arm degree is six, so these equal-weight nodes integrate its actual azimuth polynomial exactly. After azimuth average the polar expression is degree ≤15 including the projected output mode, inside the same exact finite Legendre aperture. All six resulting ξ=0 raw boxes overlap the new Legendre bank at both radial orders. ξ=±1 also overlap the independently stored joined aligned-bank rows.

## Full-interval sign, no sampling between angles
Set u=(1+ξ)/2. The actual shifted Legendre polynomial P_l(2u−1) has Bernstein coefficient (−1)^(l+i) C(l,i) at degree l. Elevate to degree6 by exact binomial products. Convert each raw six-jet polynomial to directed Bernstein coefficients and add conservative uniform finite kernel/raw pad. Denote the raw polynomials Z,K,S,M,U,T in order (normalizer, k, s, ks, ss, kss). The derivative in question is the single rational Bernstein ratio
    (T Z² − K U Z − 2 S M Z + 2 S² K)/Z³.
Multiply by exact Bernstein convolution, using degree18 in numerator and denominator. Every denominator coefficient is strictly positive. Its ratio lies between the smallest and largest coefficient ratios over the **entire** interval, preserving cancellation that independent ratio bounding would lose. The candidate finite enclosure is [−2.274897931124,−2.274893475384]. Adding the physical l≥2 closing-mode correction ≤.00115 from the prior graph (uniform in these pin directions; source count and all thermal caps unchanged) gives the strict native interval above. The tighter validated option pays only 1.18e−6. Side-arm and finite raw pad are uniform because |P_l(ξ)|≤1.

On the physical perpendicular configuration the first source derivative log_s is constrained to [.324881929062,.324882009830]. The certified end intervals [.324899928342,.324900009110] at ξ=−1 and [.324863929975,.324864010742] at ξ=+1 do not overlap it, so the released relative angle is genuinely effective, even though the mixed derivative stays negative. No claim that the smaller angular difference of the mixed derivative is resolved.

## Replay from /tmp/c16-six.pPUqrn
Use prior actual radial banks ifleft74-loop/raw125.csv, raw131.csv and ifleft74/t41.txt, regenerated via their documented commands when needed.
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-nonaxial/run.cpp -o ifleft74-nonaxial/run
    clang++ -D DIRECT_PERP -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-nonaxial/run.cpp -o ifleft74-nonaxial/direct
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-nonaxial/run "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv 0 > ifleft74-nonaxial/raw$n.csv
      ifleft74-nonaxial/direct "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv 0 > ifleft74-nonaxial/direct$n.csv
    done
    python3 ifleft74-nonaxial/verify.py
CPU only, no sample, GPU, or Git.
