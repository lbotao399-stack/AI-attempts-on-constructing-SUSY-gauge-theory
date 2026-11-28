# C15 exact positive partition supplier for the original full selected quartet

Original AP N6→2 positive lift, βW=8,m=−1/2592,b=1, true .003 full intracell cap chart and ALL free original intercell fields. No centered outer cap/conditional restriction. The target is either exact measured z=log2 four retained T/I caps with 60 exact Haar marginals and all native labels, or the tag-free reference z=0 on the same fine support. Pins October 3456e5e75cf8d4cd558955a5c7638fba2d68f464, Block b5b53828c5fb3fe94e1a69a4b0a24625371290ad, Patch 1ba0ee683120d9355e9501b8139a31e8b8b752b8, NOTE15 17afe8b9a789252b287ff4faab11af546ad16052/e1a695158d0d8dc34b9537e7fa439afc77c68f79. Actual native Clifford energy budget and 0.522% margin: c15_native_whole_even_transfer_tight.md SHA 0a64ae30b694bf0458f88a20f462bdeca5d54a2daf129d948b8e41bb0d3324d7. Native x3/color reflection law and correct source order (j0,j1,k2,k3) retained.

## Canonical Pfaffian pencil, with no inverse-squared weights

Write L=D_W+Q*Q, B=Q L^-1 Q*, real normalized charge skew C_f,C_c. C_f Q*=Q* C_c as Q is spin-independent. At fixed actual full U and original root gauge, let E_I be the real coordinate injection of the four ordered original source components at the marked origin (in rooted frame or conjugated with the actual retained root orientations, not independently redraw those orientations). Define R= i Q* C_c E_I and P0=−E_I^T C_c E_I. Then the native augmented skew matrix
   M_I(u)=[[ C_f L, sqrt(u) R ],[ −sqrt(u) R^T, P0 ]]
has exact Pfaffian congruence factorization
   Pf M_I(u) = Pf(C_f L) Pf[−C_{c,I} + u (C_c B)_I].
The plus sign is essential: R^T(C_f L)^-1 R=(C_c B)_I since the charge transpose contributes minus and i² contributes minus. No contact subtraction, no changed source ordering, and even dimension appended after fine block gives no permutation sign. Pf((−C_c)_I)=+1 in this native quartet: A_ab=A_cd=1 and all cross components zero at u=0. At u=1 the Schur block is exactly the original carried A_I=−(C_c S)_I; do not assume anything about raw signed numerator at the endpoint based on positivity of the stabilized fine lift.

For all native fine fields the chart budget gives ||B||≤.5+sqrt(1/4+1.456²/2592)<1.001. Thus at every 0≤u≤.99 the rank-four Schur block has singular lower bound 1−u||B||>.009. Its Pf is real in the correct source order: A_ab,A_cd real while A_bd=−conj(A_ac) and A_bc=conj(A_ad), for each real u since I−uB preserves the original Hermiticity/reality. More simply charged diagonal entries A_ab,A_cd≥1−u||B||>.009, each off-diagonal Pf contribution a positive square. Hence the augmented weight is strictly positive uniformly, with Pf factor >(.009)^2, retaining original positive fine Pf orientation. This is full-support over all selected links and does not demand strong-frustration/small-link conditions beyond the declared whole chart.

## Only two new full-support positive partitions, plus one actual common denominator

Let D_z be the full actual physical fine and root source-free raw normalization; let F_z(u)=integral of core Wilson, actual label/observation/root factor and exact augmented Pf M_I(u) with identical physical Haar support. All three evaluations D_z=F_z(0), F_z(1/2), F_z(99/100) are POSITIVE partition integrals on the identical labeled domain. They are not individually renormalized observables. The quartic Schur Pf polynomial has degree ≤2 in u, exactly:
   F_z(u)=D_z + u L_z + u² C_z.
Since baseline cross entries vanish and the native reflection/color composite gives E_z X=E_z Y=m_z, the linear normalized coefficient is exactly L_z/D_z=2(m_z−1). At the physical endpoint F_z(1) is the true raw full inherited ordered cofactor including the two nonnegative odd components. Existing actual oriented reflection gives zero global odd means. The strict quartic sign is therefore the sign of
  D_z R_z − m_raw²,
  R_z = D_z/99 − (2/49) F_z(1/2) + (5000/4851) F_z(99/100),
  m_raw = −(50/99) D_z + (99/49) F_z(1/2) − (2500/4851) F_z(99/100).
Indeed G4(z)=R_z/D_z−(m_raw/D_z)². All rational status is checked exactly. This is a direct no-inverse-squares supplier for the true measured connected sign when its three original raw partitions can be provided, with no observation transfer required if actual labels and output selection included. It is *not* a measured sign: no full physical raw partitions have been computed. Input must be jointly calibrated on the original D_z or independently enclosed as raw unnormalized partitions; three standalone normalized ensembles are insufficient and cannot recover these sums. At z=0 the actual labels sum exactly one and the root insertions are integrated by positive Haar degree-4 moments (only the actual original U dependence remains).

## A physically valid optional tag-free sufficient condition and interval error

For z=0 using common normalized ratios r=R_0/D_0, m=m_raw/D_0, let J=r−m². Native pointwise Clifford energy from prior proof implies Q_0≤C−(m−.5)², C=1/4+1.456²/2592: use exact Q_0=E(U²/9+a/10+b/30), pointwise a+b+[U²+(T−3/2)^2]/3≤3C, and Jensen for the common trace T (m=E T/3). No incorrect replacement of true variance by conditional variance. If additionally a valid same-law lower bound for P0 is supplied, subtract 2P0 from this Q upper using the exact earlier 6P budget. Write Q_* for any sound such upper bound; this is deliberately a conservative fallback when no actual Q moments are calculated. With physical even-root transfer u/l<γ=1.00522, a sufficient measured negative is J<−(1−1/γ)Q_*; a sufficient measured positive is J>(γ−1)Q_* (direct algebra from shared unnormalized transfer). A failure only means abstain, especially if Q_* is loose. DIRECT actual measured pencil does not need this crude auxiliary upper.

Exact signed extrapolation error strengths: rank-four raw R_z coefficients have L1=53/49<1.082, while m_raw coefficients have L1=149/49<3.041. Hence correctly shared scale input errors do not amplify by large extrapolation; interval operations still must keep actual denominator positive, and sign cancellation can still require genuinely small absolute errors. Each finite augmented Pf at u≤.99 remains absolute positive, but computing the full finite-dimensional W·Pf integral is not made cheap by positivity. No bare/unlifted mass or all-scale scope.

Replay python3 -I -B -W error verify_pf_pencil.py. No Git/GPU or sampling.

