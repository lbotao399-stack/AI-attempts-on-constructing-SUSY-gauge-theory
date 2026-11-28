# Native left74: genuine first loop after the five-odd bridge

**Strict physical result on this restricted loop.** Eight actual left odds plus the required even mediators are integrated, 66 other left odds and original outside held at +e0. Keep all five original left source marks. Accepted pin/source scope is p1/p2 radials +.6/−.6 with imaginary axes parallel or reversed, source along p1, and p3/p4 radials +.6/−.6. This is not full left74 or 168, and not arbitrary axis alignment.

## Native topology
At least three new odds in the actual left roster are needed to close a cycle connected to p1. Exact exhaustive incidence enumeration yields two first size-three choices, not a minimum-width conjecture. Chosen a=(7,3,4,5), b=(7,2,5,5), c=(7,3,6,5); v=(6,3,4,4), y=(6,3,6,4), x=(5,3,6,3), z=(5,2,5,3). Alternating physical cycle, writing C1 centers in parentheses:
    p1 -(5,2,4,3)- z -> e=(5,2,6,3) -> x -(5,3,6,4)- y
       -(6,3,6,5)- c -(7,2,6,5)- b -(7,2,4,5)- a -(6,3,4,5)- v -(5,3,4,4)- p1.
The preexisting second-pin w arm still attaches to e with no added loop. The new close path v→a→b→c→y has four literal h6 even kernels, all + phase-zero; no extra primitive joins two free odds. True profiles:
    W_a=exp(2ku)F7^4, W_b=W_c=exp(3ku)F7^3.
Remove one held F7 at each v and y, retaining F7² at v and F7¹ at y. Six-jet source stays in original marked unary p1 and two original marked pair C1; the four new closing h6 and three profiles are source free. Original active topology has 45 even factors and 37 ordinary bonds, so unintegrated native raw score bound is 397.

## Sparse contraction with physical thermal dual
At every radial pair, define H_l as the l-th exact Legendre coefficient of one native h6. The closing bank is
    K_l = H_l diag(W_a w) H_l diag(W_b w) H_l diag(W_c w) H_l,
where w are normalized radial Haar quadrature weights and all factors carry first k derivatives. Store full directed interval radial tables for l=0,1,2. Kept loop uses l=0,1 only, with full rigorous omitted modes below.

Conditional on p1's accepted fixed axis and p2 collinear, angular azimuth m=0 exactly, not an approximation. At s=0 the source λ kernels F,F_g,F_gg are diagonal in harmonic degree. Denote T multiplication by cos θ, exact tridiagonal Legendre recurrence. On the marked x→y edge (input x, output y), diagonal kernels D0,D1,D2 are the unmarked spectral projections of F,F_g,F_gg respectively, with k-duals. The s operator and ss operator are
    S = −2(r_x D1 T + r_y T D1),
    SS = g_ss D1 + 4(r_x² D2 T² + 2r_x r_y T D2 T + r_y² T² D2),
where g_ss=2−2(6+u_x+u_y). No approximation on source harmonics. For output degrees 0,1 this gives exactly [2,3,4] allowed input/output slot counts for orders s^0,s^1,s^2; no input above degree3. The outside e junction need only project degrees 0..3 by exact factorial Gaunt, and right-edge v–p1 uses original marked moments ∫P_l F_mark at l=0,1. Sum full s jets by Leibniz, including the p1 unary and x–y/v–p1 source cross. Pair with the true radial K_l(v,y); no u-based rank-one or angular-independence factorization.

Asymptotic at fixed Taylor apertures: O(N³ L_c + N²(T+L_arm)) work and O(N² L_c+NL_arm) storage, with L_c=2 retained closing degrees, T=41 local/direct angles, and arms L_arm=7 including 0. The O(N³) part is the positive four-edge radial bank (three bounded center/radius BLAS products); subsequent marked closure only O(N²) with finite nine degree/derivative slots, using precomputed k dual. This does not lower unrelated global cyclic width5 buckets automatically.

## Control, tails and actual sign
The radial bank uses positive h6 degree24 interpolation and one unmarked exp through degree48 per profile; angular-radius parity yields polynomial degree ≤192 at new chain interior, within both 125 and 131 exact radial apertures. Original outside arm cuts retained through l=6 with <4e−18 value and <3e−16 raw k per arm. Directed double interval arithmetic from pinned numerical source (with strict signed sums and BLAS error terms), plus explicit conservative 1e−9 raw-Z pad, covers the remaining finite positive F/exp/Bessel errors and supplied angle/radial interval conversions.

For exact h6 coefficient ratio a_l≤(1/(2l+1)!!)^2 via two primitive convolutions, positive products yield K_l/K0≤a_l^4. The k score of coefficient K_l is ≤128+8l (bridge unaries 88 plus four h6 scores ≤4(10+2l)); this includes every retained thermal derivative. Summing l≥2 tail and transporting to same normalized W jets with five source marks and E=397 yields generic mixed error <.00115 throughout this restricted accepted-pin topology. Using previously validated actual h6 a₂<.0009452 and a₁<.043356 yields value omission <4.0e−12 and raw k omission <5.75e−10, then mixed error <1.18e−6. Strict sign does not rely on inherited sharper bounds.

At v=y=.6 the closing kernel's true half opposite-orientation contrast divided by K0 lies in [1.5270587325e−7,1.5270587916e−7], k derivative in [3.4623283654e−7,3.4623337174e−7]. Residual radial odds defect is in [1.2396993114e−10,1.4722459719e−10], rejecting exact radial separability as well. Both 125/131 verify all 12 (mode and endpoint) raw value/k windows, and full stored raw banks are reproducible.

The true joined visible mixed derivative with parallel p2:
* generic strict: [−2.276047673011,−2.273743725470];
* sharper native: [−2.274898853011,−2.274892545470].
Reverse p2 generic strict: [−2.276047680955,−2.273743733338]. All six joined raw jets overlap across 125/131. A separate legacy control sets K0=1, K1=0 and restores held unary factors v,y: every one of six raw jets for both orientations overlaps the original 5-odd bridge and angular/Gaunt independent replay. With sharper tail the actual loop shifts mixed sign further negative from this old cut, difference [−3.550116e−5,−2.643974e−5] at parallel pins. This comparison is conditional only.

## Replay
From /tmp/c16-six.pPUqrn:
    python3 ifleft74-loop/geometry.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-loop/radial.cpp -framework Accelerate -o ifleft74-loop/radial
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-loop/join.cpp -o ifleft74-loop/join
    export VECLIB_MAXIMUM_THREADS=1
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-loop/radial "$f" > ifleft74-loop/raw$n.csv
      for key in 0 1; do
        ifleft74-loop/join "$f" ifleft74/t41.txt ifleft74-loop/raw$n.csv $key > ifleft74-loop/join$key-$n.csv
      done
    done
    python3 ifleft74-loop/verify.py
    python3 ifleft74-loop/join_verify.py
One CPU, no sample, GPU or Git. Reference comparison uses ifleft74-bridge/gaunt125.csv and raw131.csv. Verified bank and join receipts are separate.
