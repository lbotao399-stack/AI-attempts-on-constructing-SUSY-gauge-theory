# C16 actual86: mirrored fourth hinge, certified degree-24 rank3, 4+4 native shell

Add actual q86=(2,7,8,4) on top of native85. Its near x'=(1,7,8,3) is on the genuine B3 arm; its detached y'=(3,7,8,5) is the physical upper node of the previously unmarked theta arm. Four original external separator quaternions held at +e0. Ten literal source marks retained and the real 26 distal odds jointly integrated. Four other right interface odds remain pinned. Scope is not right90, 168 or full original orbit.

## Physical fourth hinge and directed positive radial reference

Native pair C1=(1,7,8,4),(2,7,8,5) are actual h6,+/+, and the two private C1=(2,6,8,4),(2,7,9,4) are F7,+, with original direct exp(4ku). Existing q0 native center moment code is reusable by verified identical source-free h6/F7 geometry, undoing its historical +4 k center for this new q. The exact reference integrates three preceding monopoles as in 85, and multiplies by the *nonseparable* fourth native radial kernel at x',y'. The two old pinned F7 factors at these recipients are removed, once.

Represent the fourth positive monopole by its previously independently validated 25x25 degree24 Bernstein coefficient matrix C. Obtain a directed, rank-three cross decomposition from its three exact-rational pivot centers (24,24),(10,10),(0,0), explicitly differentiating every factor and quotient. The finite-polynomial rank-three residual relative to the positive C is <9.669e-13 for value and <2.694e-11 for physical k, independently matching all 625 coefficient windows, with true positive-k kernel tails added in the normal model budget. Positivity of each Bernstein basis converts coefficient residual into continuous two-variable pointwise residual; no low-rank fit or empirical SVD tolerance. Rank one would have had 1.846e-4 value and .00438 k residual and was rejected. Rank factors may have sign. They are used only as linear arithmetic pieces using rigorous signed matrix products, not as positive physical laws. The sum recovers the positive reference up to the exact directed residual; all physical envelope estimates use that positive reference.

For each rank factor its near polynomial multiplies original local node44 at x' before integrating the near B3 arm, and detached polynomial multiplies actual theta node8 at y'. Each rank reduces to a real two-boundary (x,A) radial contraction as in 85. This replaces one degree24 unary per side with one degree24 polynomial; the exact finite radial aperture stays unchanged. Independent full 125^2/131^2 contractions agree on all four raw jets, after summing the separate three directed terms. Physical raw scale stays 256^61 and k subtracts 168 times its paired value. No absolute physical partition inferred.

## Four-coupler original angle bound

At fixed radii, integrate x' through the two clean source-free near h6 links to A3 *before* bounding any mode of the fourth coupler. No other new coupler or source interacts with x' on this cap side; its remaining q-boundary route is radial. Thus effective fourth x'→A3→y' normalized angular mode ratio is at most a_l^4, not merely a_l², and derivative includes all four actual mode ratios. Keep scalar 85 paired bounds. For pair(1,4) the old x side must also pass two clean h6 edges, giving equal-mode a_l^8; pair(2,4) similarly a_l^10. Pair(3,4) needs no additional near suppression and is bounded by a_l^5 b_l. The scalar own ss pieces retain the same phase-zero clean paths as the base because the source after integrating the common rotation is scalar on its own marked branch. Singletons vanish in all scalar terms by independent rotations of the reference halves. Bound triple/quad corrections involving new U4 by U4 times the old sum of all ≥2 perturbation products. Derive the k corrections through every modal derivative and original same-law thermal score, not an unweighted approximation.

For source s×s, retain exact rank1 singleton normalizing factor 1/3 and actual detached F7 score <=1/6. New singleton uses worst near mark amplitude mu<=.088104 at A3 and its a1^4 coupling. For higher terms, use unconditioned source bounds after integrating the unchanged marked near branch, and U4 times all nonempty old perturbation products. Use actual explicit slopes, and same E=5000,M=10 derivative envelopes as previously, now including four extra native C1 and the direct q bridge. Aggregate scalar residual <6.6e-6; s×s residual <.000174. This is a directed correction to the fully angular original 86-cap, not just the numerical monopole answer.

## First true 4+4 distal transmission

The newly opened x' lies at exact depth 2 in the second original 6-link distal h6 pipe, and x already intercepted the first at depth 2. The remaining two genuine outbound shell pipes are **4+4**, not 4+6. Recompute both original continuous positive degree24 Bernstein transfer matrices at both independent rules after deleting only the two earlier interiors on each. Each radial relative rank-one residual <3.918e-10, differentiating residual before normalization <4.100e-8, mode-zero original score <108. Add the original finite-to-native pads to each. Under the original central outer pins the arbitrary genuinely coupled 26-distal law at the two entrances still rotates jointly, forcing equal mode and allowing angular estimate sum(2l+1)a_l^8. Propagate k with generous (3000+20l) envelope and 2*4000 covariance contribution, independently for each normalization scalar. Then compare the old/new factors, retaining every original s-independent coupled shell field. Exact physical cap and shell bounds are in if86-joined.json.

## Certified sign

Radial reference (model pad included) [-9.034379299810,-9.008786857149]. Angular raw relative upper errors <=[6.573365e-6,.033911349,.000895329,4.689609724], giving true cap60 [-15.738209043044,-2.304909163464]. The original new 4+4 shell transport adds |J−1|<2.090031e-8 and normalized |J_k|<.000226243. The unrestricted-on-those-26, actual restricted86 physical log_kss is **[-15.781667300989,-2.261450503382]**, strictly negative. The wider interval from adding the fourth-coupler estimate does not imply any monotonic physical change.

Replay with previous staged sources:
    python3 if86_rank.py
    python3 make_if86.py
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface86_near.cpp -framework Accelerate -o /tmp/c16-if86-near
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface86_det.cpp -framework Accelerate -o /tmp/c16-if86-det
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface86_shell.cpp -o /tmp/c16-if86-shell
    for n in 125 131; do
      if [ "$n" = 125 ]; then a=10; b=8; else a=11; b=9; fi
      /tmp/c16-if86-shell "if86-shell-$n.txt" > "if86-shell$n.csv"
      for r in 1 2 3; do
        VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if86-near "native48_orbit_shell_sixth_4ax_input_$n.txt" "$a" 7 "if86-rank-$r-near.txt" > "if86-near$r-$n.csv"
        VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if86-det "native48_orbit_shell_sixth_detpayload_input_$n.txt" "$b" 1 "if86-rank-$r-det.txt" > "if86-det$r-$n.csv"
      done
    done
    python3 native48_orbit_shell_sixth_interface86_exact.py

No prior85 rerun, no Git or GPU.
