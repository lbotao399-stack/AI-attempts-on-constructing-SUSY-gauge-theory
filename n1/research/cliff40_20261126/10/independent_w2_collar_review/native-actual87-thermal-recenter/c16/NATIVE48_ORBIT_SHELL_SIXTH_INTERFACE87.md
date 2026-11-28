# C16 actual 87: same-y' fifth hinge and tighter thermal centering

All four original external separator quaternions +e0; ten literal marks; three right interface odds remain pinned. Release physical q=(4,7,8,4) from true86. It connects near A1=(5,7,8,3) through h6 C1=(5,7,8,4), and the same detached y'=(3,7,8,5) as fourth hinge through h2 C1=(4,7,8,5). Native private F3,+ and F5,− and exp(2ku) retained. Remove only the old pinned F7 at A1 and F3 at y' in addition to the already correctly removed fourth-hinge F7. This scope is not full right90, 168, or the original orbit.

## Real radial reference and bounded cross ranks

For the fifth actual h6/h2 monopole use positive 25×25 degree24 Bernstein coefficient matrix C. At h the squared scalar kernel polynomial is (h−2)^2+(4h−4)(x+y)+8xy in unit radial coordinates; h2 has a zero corner coefficient but the complete kernel stays strictly positive. Both 125/131 original-node rules independently compute all 625 coefficient duals. Fifth rank2 exact rational pivots (24,24),(10,0) give relative value <1.2e-6 and absolute raw physical k error divided by C <1.66e-5. Fourth rank2 errors <1.926e-8 and <4.221e-7. Rank factors can be signed; they are used only for interval-linear arithmetic. On the joint positive physical reference, ratio derivative quotient adds a score cap 40 times value residual for each physical hinge. Coordinatewise Bernstein coefficient bounds propagate continuously since basis nonnegative. Combine both rank residuals by product rule.

Each of four terms is a complete true two-boundary (x,A) radial contraction carrying physical four jets. At near node30 replace held F7 with one degree24 rank factor. Detached y' node8 gets both polynomials instead of the two removed degree24 factors. Native y/z theta, actual source marks, previous near parallel arc and all true radial factors retained. Both independent full radial rules replay. Physical node output multiplication remains 256^61, original arithmetic k center168.

## Centered thermal improvement

Actual cap61 roster has 238 active C1 (including 3 retained explicit even auxiliary sites), 182 ordinary direct primitive incidences, and at most 24 further explicit auxiliary primitive incidences. Every positive integrated C1 log_k derivative lies in [0,8] at k=1: F is the average of exp(kX) for symmetric X in [−8,8]. Each primitive derivative lies in [−1,1]. Conditioning, integrating or monopole averaging positive original weights preserves the same bounds. Thus the true uncentered physical score is in [−206,2110]; after inserting original +168 and subtracting a constant 1120 from the score, its absolute envelope is **1158** instead of 5000. Implement by subtracting 1120 Z from K and 1120 S from T; constant cancels identically in T/Z−K S/Z². This is applied only to positive physical radial/cap weights, never to a signed rank piece. Physical source bounds M=10, raw second 110, and derivative of second mark 210 unchanged.

## Actual angular pairing, including A–A1 hard pair

After clean stem contractions, the true five couplers have fixed-radii powers in the normalized a_l (h6), b_l (h2) caps: (2,0),(4,0),(1,1),(4,0),(1,1), respectively. As before scalar singleton contributions vanish by independent rotations. Pair projections match equal l. Pairs(1,5),(2,5) use the additional two native clean x→A2 h6 links, and (4,5) already receives the clean fourth-hinge x' transfer.

For (3,5) use true conditioned near A–A1 kernel: short ring path h6/h8/h8/h6 and long ring path with h6²h2² outside the actual positive middle parallel detour. At degree 1 native primitive i1/i0<=1/3 via positive power series coefficient comparison; higher <=2/(2l+1)!!. Short sup s and long sup t around their positive monopoles bound the true normalized correlation moment by c=(s+t+st)/(1−s−t−st)<.0032, met on the same physical paired angular law, not independently averaged A/A1. The centered derivative amplitude of that correlation is at most 2000c: normalized slope for h6/h2 mode <=24+2l times its bound; primitive <=l+4; middle parallel detour consists of six actual h6 edges, allowing raw angular score 48 and normalized moment derivative 96. The unmarked angular derivatives of each full arc are therefore at most 300 times their corresponding summed tail, including analytic geometric convergence; then differentiate positive common normalization. Near own scalar ss averages to a radial insertion at A because its marked branch meets near only at A, so both clean arc estimates survive.

Higher groups incident to x exactly once transmit that term through the true two clean h6 links before sup bounding. Groups carrying both x couplers remain coupled. For cross s×s, use near conditional source <=.088104 at other contacts and <=.000664 at x, actual detached F7 first <=1/6, and exact 1/3 spherical singleton coupling. Higher groups bound absolute products times source norms. Include physical normalized derivative powers and explicit source coefficient derivatives with reserve 500 above centered base score 1158. Model scalar and angular additions are all directed interval corrections, not omitted by reference shorthand.

The prior genuine 4+4 shell ratio bounds apply unchanged at true entrances x and x', since q87 shares no original C1 with that region. The original 26 newly Haar-integrated odds remain genuinely coupled, not conditionally replaced by independent means.

## Certified result

Independent four-jet 125²/131² combined radial intervals all overlap. Including rank and finite-kernel errors gives radial reference [−9.301278376678,−8.741887307182]. Relative native angular raw error <=[1.4149684e−5,.022500429,.001956359,3.168001487], including true physical mixed derivative. Thus actual angular cap61 is [−13.972032471162,−4.071044778681]. After the original coupled 26-shell 4+4 score transport, **true restricted 87 mixed log_kss is [−14.003017053692,−4.040059701013]**, strictly negative. No absolute partition, monotonic sign change versus 86, or alternate-pin claim.

Replay using prior 86 coefficient/shell assets, no rerun of either numerical cap:
    python3 make_if87_hinge.py
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface87_hinge.cpp -o /tmp/c16-if87-hinge
    for n in 125 131; do /tmp/c16-if87-hinge "native48_orbit_shell_sixth_hinge_input_$n.txt" > "if87-hinge$n.csv"; done
    python3 if87_rank.py
    python3 make_if87.py
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface87_near.cpp -framework Accelerate -o /tmp/c16-if87-near
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface87_det.cpp -framework Accelerate -o /tmp/c16-if87-det
    for n in 125 131; do
      if [ "$n" = 125 ]; then a=10; b=8; else a=11; b=9; fi
      for r in 1 2; do for s in 1 2; do
        VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if87-near "native48_orbit_shell_sixth_4ax_input_$n.txt" "$a" 7 "if86-rank-$r-near.txt" "if87-rank-$s-near.txt" > "if87-near$r$s-$n.csv"
        VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if87-det "native48_orbit_shell_sixth_detpayload_input_$n.txt" "$b" 1 "if86-rank-$r-det.txt" "if87-rank-$s-det.txt" > "if87-det$r$s-$n.csv"
      done; done
    done
    python3 native48_orbit_shell_sixth_interface87_exact.py
No Git, GPU, new sampling, or prior 86 replay.
