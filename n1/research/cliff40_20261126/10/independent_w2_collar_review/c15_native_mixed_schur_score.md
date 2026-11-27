# Minimal same-law mixed source/score estimator with raw contacts

Use #144 a901387556ac578738baa8c5e0c5360bcc865656, n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md (blob b87daed94a7e569aea587fe8b4033055e2efeb62), lines 104–137 (ordered terminal tangent) and 198–213 (moving contacts). #156 99659dfc3f2bd752fd64dc763bc05c4aa2155a59, n1/research/cliff40_20261126/03/admitted_curved_history.md, §7 lines 553–589 and #173 6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8 native_body_face.md lines 352–379 give the original fixed-law and ordered source projection. The following is an estimator identity, not a sampled native result.

For common underlying integration ρ over original fields and all labels, define u as the raw weight, v as the unnormalized marked source coefficient, and D=Eρu, N=Eρv. The mark can depend on both actual directions λ,τ. For any smooth commuting scalar directions and D ≠0, use t=(λ,τ) operator order below:
  D³ ∂λ∂τ(N/D)
   = D² N_{λτ} − D(D_λ N_τ + D_τ N_λ + D_{λτ} N)
     + 2 D_λ D_τ N.
At fixed history with noncommuting directional vector fields, evaluate ordered contact v_{λτ},u_{λτ} and v_{τλ},u_{τλ} separately (the other terms are symmetric); the difference is precisely first derivative of normalized N/D along their commutator with the chosen order convention. Never silently symmetrize a moving reference direction.

An explicit independent-three-history numerator is
  H = v_{λτ,1} u_2 u_3
      − v_{τ,1} u_{λ,2} u_3 − v_{λ,1} u_{τ,2} u_3
      − v_1 u_{λτ,2} u_3 + 2 v_1 u_{λ,2} u_{τ,3}.
Pair this with G=u_1u_2u_3; E H / E G is the target and E G=D³. Optional average over all six permutations of block labels; it preserves expectation and reduces variance. No division by an individual u, so atom zeros and signed rows are allowed. A ratio of estimated expectations is not unbiased. One block must keep correlated Schur marks, likelihood, normalization and score computed on the same original field/tag draw, and only the three blocks must be independent. Within-block tag integration may be exact or use conditionally unbiased raw-jet averages. Without iid outer draws, use theorem-backed joint moment enclosures instead.

## Native example on genuine ordered charge insertion (not a moved history)

Retain original 48→16 first positive lift and original neutral ηη coefficient A_x=ReTr(P_x G)/2, G=L^-1 as in c15_native_original_pair.md. Take λ a **real incoming mass deformation** in L, not the nilpotent mark itself and not Rep.beta, and τ an original left-angle at a fixed generic compact terminal link. At fixed U/t, hold true Q_f, gauge predictor, β_noise, penalty and terminal generator fixed, varying L=L_0+λI only and V_e(τ)=exp(τT)V_e(0) only. For |λ|<1/2592 the earlier oriented lift has a positive gap and the polynomial Pf ratios stay positive. This supplies a genuine marked source plus score direction, but does not claim Calendar / physical critical history.

The original inverse and same-matrix repeats on the marked columns give
  A=ReTr(P_x G)/2, B=∂λA=−ReTr(P_x G²)/2,
  M=∂λlog Pf(CL)=Tr(G)/2,
  S=∂τlog K=z ReTr(T V_e Q_e^-1)/2.
The global trace in M is a separate all-coordinate input; the local source columns alone do not supply it. M is real near real λ on the physical oriented branch (equivalently take its real part). Neither λ changes S nor τ changes M,B,A at fixed U/t in these particular scalar directions. Thus both orders give identical jets:
  (u_λ,u_τ,u_{λτ})=u(M,S,MS),
  (v_λ,v_τ,v_{λτ})=u(B+AM,AS,(B+AM)S).
The (BS) contact must not be discarded as though A independent of λ. No derivative of Haar normalization in τ: native noise partition depends on z held constant, not its translated center; for moving z or references put u_{λτ}=u(S_λ S_τ+∂λ S_τ) and v_{λτ}=u(A_{λτ}+A_λ S_τ+A_τ S_λ+A(S_λ S_τ+∂λS_τ)) where u≠0, or use raw jet construction at zeros. Moving Q_f may similarly insert −G(∂L)G, not merely B above. These are fixed-law derivative identities, not sampled nonzero signs; at V=I angular oddness can make the complete mixed slope vanish despite the local contact.

Equivalently, at any point where u defines a probability μ=uρ/D in this positive example, F_{λτ}=Cov_μ(B,S)+Cum_μ(A,M,S), with Cum=E[(A−EA)(M−EM)(S−ES)]. This is the **same** source-plus-score quotient, not an independence replacement. For known exact μ draws one can estimate with independent three histories via
  (B1−B2)(S1−S2)/2 + A1 M1 S1 − A1 M1 S2 − A1 M2 S1 − A2 M1 S1 + 2 A1 M2 S3.
Generic terminal values require checking the actual same-law moments. At u near zero the unnormalized-estimator form is preferable. No actual admission, mixed-moment acquisition, or theorem of nonzero sign is claimed.
