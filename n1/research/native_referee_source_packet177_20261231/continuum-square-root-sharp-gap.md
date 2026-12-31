# Stronger continuum harmonic curvature gap by square-root refined Kato (Dec31)

Companion U13-continuum-harmonic-SU2-curvature-sharp-action-gap-dec31.md, independently narrow ACCEPT its elementary K4 cubic constant, exterior projection refined Kato and cutoff proof gives Wilson threshold 9π²/8. This note gives stronger *continuum R4 exact* harmonic SU(2) gap using w=sqrt(|F|) and correct H¹ regularization/cutoffs, no transfer to actual discrete packets or stochastic histories claimed.

Normalization original ⟨X,Y⟩=−Tr(XY)/2 on su(2), unit quaternion basis e_a, [e_a,e_b]=2ε_abc e_c. |F|²=Σ_{i<j}||F_ij||² (one stored orientation), E=∫|F|². Bare Wilson plaquette cost s(exp X)=1−Tr(exp X)/2=||X||²/2+O(||X||⁴), hence continuum Wilson action E/2. In standard Yang–Mills trace convention (1/2)Σ_{μν}∫−Tr(Fμν²)=2E, standard instanton 8π² corresponds to E=4π² and Wilson action2π². No mixing of Lie normalization by factor 2.

1. Cubic/Bochner. Let K_ij=Σ_k[F_ik,F_kj], H=Σ_{i<j}⟨F_ij,K_ij⟩. U13 verified elementary bound |2H|≤8/√6 |F|³ by common triangle orientation, K4 off-diagonal norm matrix trace cubic maximum. Independently selfdual/antiselfdual orthonormal basis ω1=(12±34)/√2, ω2=(13∓24)/√2, ω3=(14±23)/√2 yields H=−6√2 det(F^+ color triple)+6√2 det(F^- color triple) up to consistent orientation choice, mixed zero (opposite su2 spacetime blocks commute); implies same absolute bound by determinant AM-GM. Only K4 derivation needed. For smooth R4 Yang–Mills d_AF=d_A*F=0, D²F=−2K and
    (1/2)∆ u²=|DF|²−2H, u=|F|.
U13 exterior projection proof: A=DF, wA=d_AF and cA=−d_A*F, ww*=cc*=3I and wc*=0; projection of ξ⊗F onto joint kernel has norm²=(2/3)|F|². Thus refined Kato |∇u|²≤(2/3)|DF|² a.e. u>0, distribution/Lipschitz at zeros. Exact normalization.

2. Regularized square-root. For ε>0 set u_ε=(u²+ε²)^1/2, w_ε=u_ε^1/2=(u²+ε²)^1/4, smooth positive. Derivative identity
    u_ε ∆u_ε = |DF|²−|∇u_ε|²−2H
and |∇u_ε|²=(u/u_ε)²|∇u|²≤(2/3)|DF|² (at zero derivative of u²=0) imply
    u_ε ∆u_ε ≥ (1/2)|∇u_ε|²−2H.
Compute exact w_ε ∆w_ε=(1/2)∆u_ε−(1/4)|∇u_ε|²/u_ε, so
    w_ε ∆w_ε ≥ −H/u_ε ≥ −(4/√6) u³/u_ε ≥ −(4/√6) u² .
The refined Kato coefficient 2/3 is exactly the cancellation needed; no negative singular derivative term. Use right side u², NOT w_ε^4 globally (would introduce infinite ε constant); u finite L² by assumption.

3. Test compact smooth cutoff χ. Multiply by χ² and integrate ordinary scalar Laplacian by parts:
    ∫|∇(χ w_ε)|² ≤ (4/√6) ∫χ² u² + ∫|dχ|² u_ε.
For each fixed compact χ, χ w_ε→χ sqrt u in L²; RHS bounded and convergence u_ε→u on compact. Lower semicontinuity yields χ w∈H¹ and same inequality with u, w=sqrt u. Thus no prior global DF or grad sqrt u integrability required, no missing zero-set term.

4. Take χ_R=1 on B_R, supported B_2R, |dχ|≤C/R. Boundary
    ∫ |dχ_R|² u ≤ C R^-2 |annulus|^1/2 (∫annulus u²)^1/2
                  ≤ C(∫annulus u²)^1/2 →0
in 4 dimensions by finite action. Use sharp Euclidean scalar Sobolev ||ζ||_4²≤C_S||∇ζ||², C_S=3/(4π√6)=√6/(8π), for χ_Rw∈H¹ compact support. Since ||χ_Rw||_4²→√E, obtain
    √E ≤ C_S (4/√6) E = E/(2π).
If E>0, E≥4π², i.e. continuum Wilson action≥2π². This is stronger than simpler DF Kato/Hölder threshold9π²/8 and equals standard instanton normalization. It is an exact deterministic finite-action smooth continuum harmonic curvature theorem; if E=0 field curvature zero. Equality classification not asserted.

5. Approximate/localized curvature: w trick divides by u_ε and exact refined Kato uses harmonic constraints; for approximate d,δ errors one must control derivative defect with inverse sqrt/u weights or use simpler robust χF threshold9π²/8 (U13 cutoff) which only needs L²-relative derivative defects. Do not claim this stronger 2π² threshold persists for approximate rough interpolation without additional weighted control near zeros and boundary. Actual lattice coarse weak near-harmonic sequences require discrete interpolation and localization support/source; separate proposed receiver. No implication for physical action probability or U score.
