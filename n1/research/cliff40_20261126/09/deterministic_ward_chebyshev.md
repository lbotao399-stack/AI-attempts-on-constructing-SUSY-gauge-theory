# Faster deterministic bare inverse grouping by the actual singular-value gap

Issue #143 / PR #208, input 27a271aa. Supplement to `deterministic_ward_root_invoice.md` §3. Same W5 actual compact replica operator M#=D_W+Q^T Q, gamma=2/[L³(L²−1)], ||M#||<10, Re M#≥gamma and charge C_f unitary. This is deterministic real values only; no complex moving jet or physical radius admission claim. No new W5 normalization.

Write M=M#, H=M† M, a=gamma², b=100. The actual mass gap implies sigma_min(M)≥gamma, so aI≤H≤bI. Hermitian adjoint is legal here on real compact V; this is not a holomorphic extension in V marks. Actual propagation H is at most two coarse cells, with same whole local raw replica reads in radius two plus the original fixed margin. Define scalar polynomial

    Z(t)=(b+a−2t)/(b−a), z0=Z(0)>1,
    q_C=(10−gamma)/(10+gamma),
    P_s(t)=T_s(Z(t))/T_s(z0),
    R_s(t)=(1−P_s(t))/t,

where T_s is the Chebyshev polynomial defined by T_0=1, T_1=z, T_{k+1}=2zT_k−T_{k−1}. Since P_s(0)=1, R_s is a genuine polynomial of degree ≤s−1, no singular evaluation at t=0. For t∈[a,b], |T_s(Z(t))|≤1 by T_s(cosθ)=cos(sθ). The exact recurrence at z0=(q_C+q_C^-1)/2 gives T_s(z0)=(q_C^s+q_C^-s)/2, so sup |P_s|≤2q_C^s. Consequently

    ||P_s(H)||≤p_s:=2q_C^s,
    ||R_s(H) M† C_f^-1|| = ||(I−P_s(H)) M^-1 C_f^-1|| ≤ (1+p_s)/gamma.

The equality uses H^-1 M†=M^-1 and local unitary C_f. Exact bare G=(C_f M)^-1 is

    G = Σ_{n≥0} P_s(H)^n [R_s(H) M† C_f^-1]

when p_s<1, by polynomial identity H R_s=I−P_s and geometric operator convergence. Nothing commutes M† past R_s. All coefficients are true grouped finite stencil polynomial entries, not absolute sum of hopping paths.

As in deterministic root §3, each P_s entry and each residual entry reads the entire scalar raw replica ball of radius 2s+2 around initial parent (H^s range2s; R_s M† degree 2s−1). Both endpoints/thermal seam metadata included. At B≥2s+2 it is one native B-ball. Let n_F=12L^4, original support exponent w; put

    q_G^C=e^w n_F(4s+1)^4 p_s,
    a_R^C=e^w n_F(4s+1)^4(1+p_s)/gamma,
    b_Q^C=n_F(4s+5)^4 q_G^C,
    b_R^C=n_F(4s+5)^4 a_R^C.

These price row/column/count of starting anchors of actual full base support before coefficient summing, uniformly arbitrary compact V at stage. Choose s before late B so q_G^C≤1/2 (fixed L,w). Exact rooted/row geometric bounds as before, but no gamma/100 outside:

    A_G ≤ a_R^C/(1−q_G^C),
    B_G ≤ b_R^C/(1−q_G^C)+b_Q^C a_R^C/(1−q_G^C)^2.

This gives an alternative sufficient physical radius gate by replacing the G bounds in deterministic Ward root §4; choose whichever true upper smaller. It improves group contraction from 1−gamma²/400 to (10−gamma)/(10+gamma), no new assumption on actual mass. Illustrative unissued parameters L=3,w=0: solving these conservative group inequalities numerically gives s about 4.19e8 for old scheme vs about 2.97e4 for this scheme; these are merely ordinary floating point illustration, not certified actual calendar or ζ admission. Actual w, L and source/covariance numbers must be supplied independently. Nothing here improves the actual mixed interacting or compensated shifted operator jets.

`DeterministicWardChebyshev.lean` own compile exit0, three declarations (recurrence and z0_identity standard axioms; residual_factor axiom-free; no sorryAx). `verify_deterministic_ward_chebyshev.py` exact PASS 50 rational Chebyshev denominator, residual polynomial and actual ordered inverse proxy matrices. Independent mathematical Astra referee PASS at real-value deterministic scope, including singular-value norm and full raw support; independent final replay Lean three declarations and Python50 PASS. Internal AI review, not human refereeing. Main deterministic rooted proof independent of this supplement.
