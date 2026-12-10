# Actual Wilson microscopic trace and local mass: exact EOM and its Wilson remainder

R111 D06 Issue #300 / PR #303; input d79e73b39f650cbbad1223400788c7324e028833, operator Renko6626, native Dot root derivation, distinct review. No Codex. This is an exact additional bridge for the scalar trace of the microscopic E14 stress and the same original mass source, not an identification with the renormalized continuum trace anomaly.

Use the un-improved Wilson E14 (19),(30),(31), blob c0622959cf28b586e86b71bf18abdea4ca146998 @20c81a7a584bd7bbb7f075150311114b44cb6b7f, and R102 [torque_candidate.md](torque_candidate.md) a9e8f345561ec7cd75721079cfca2503e3bcc1ad, complete original Grassmann EOM (1)–(2), sign M(J)=−λ^T C J λ/2. Use the same actual periodic fine AP shifts T_μ and all spin/color, no change of mass or orientation. For this section choose the literal **site-centered incoming/outgoing average** of each diagonal Wilson bond stress (this is a specific local trace reading, not another exact choice of divergence for arbitrary local tests). R111 common-cell stress Ward uses a different common cube center H; do not insert this site-centered trace into that identity without its actual filter.

Let
```
  C_μ=(T_μ+T_μ†)/2,   W_μ=1−C_μ,    ∇_μ=(T_μ−T_μ†)/2,
  D=mI+Σ_μ (W_μ+γ_μ ∇_μ),
  A_μ=Σ_(e∥μ)(D_e^+−D_e^−)=−∇_μ+γ_μ C_μ.
```
These are exact operators on every original compact link field, including seam. For a fixed μ, T_μ is unitary, hence C_μ and ∇_μ commute, ∇_μ²=C_μ²−I. Diagonal stress (30) has no curvature derivative term, since F_{μμ}=0. Define L=Σ_μ {A_μ,∇_μ}/2 (uniform trace of its fermion bracket, actual T^f=−M(L)). Then
```
 R = Σ_μ (W_μ−W_μ²−γ_μ W_μ ∇_μ),
 L = D−mI+R.                                         (1)
```
Indeed −∇²=2W−W² and γ C∇=γ∇−γW∇. No noncommuting directions were exchanged. On flat fields the residual has Wilson second/higher differences; on arbitrary fields still exact, no smallness follows from its name.

At fine site x, let P_x project its full twelve spin-color components. Its incoming/outgoing average of the two signed bond-difference halves in the μ direction is {P_x,A_μ}/2 (each actual incident hop reads one endpoint x, with multiplicity even if wrap). Thus the precise site-centered diagonal-bracket trace is
```
 L_x= 1/4 Σ_μ {{P_x,A_μ},∇_μ}
     = {P_x,D}/2 − mP_x + R_x,
 R_x= {P_x,R}/2 + 1/4 Σ_μ [A_μ,[P_x,∇_μ]].           (2)
```
Here {{P,A},B}−{P,{A,B}}=[A,[P,B]] by expanding the four products. The second term in R_x is the **source-dependent** point-splitting commutator; it cannot be dropped when the trace test is local. Its sum over x vanishes by ΣP_x=I, but it is part of the actual trace source at nonzero momentum. All R_x are bounded finite-rank compatible affine real Majorana/γ5 sources: the equality (2) expresses them as combinations of actual compatible L_x, {P_x,D}/2 and scalar P_x. No physical vector U(1) used.

Put q_x=M(P_x), e_x=M({P_x,D}/2), r_x=M(R_x). For the original oriented Pf polynomial the change λ→(1+t P_x/2)λ, differentiation of the complete Berezin integral, proves `⟨e_x⟩=6` (as in R102). It holds on each fixed original gauge background as an **undivided** identity including Pf zeros. With the same actual gauge measure and independent local compatible source J_y, differentiating at zero gives
```
  Cov(e_x,M(J_y)) = −⟨M({P_x,J_y}/2)⟩,             (3)
```
where Cov means the original normalized connected Grassmann coefficient, not positive covariance of divided scores. This is because the source derivative of e_x(D+zJ_y) is the displayed local contact and the normalized expectation of e_x(D+zJ_y) is the constant 6. A source-independent pure gauge spectator has exact zero covariance with e_x, also directly by undivided identity. For general source-dependent metric seagulls retain their own derivative in addition. In particular (3) for J_y=P_y gives −δ_xy⟨q_x⟩.

The actual site-centered fermionic trace T^f_tr,x=−M(L_x)=−e_x+m q_x−r_x therefore obeys
```
  Cov(T^f_tr,x,q_y) = m Cov(q_x,q_y) − Cov(r_x,q_y)
                         + δ_xy ⟨q_x⟩ .             (4)
```
This matches the sign of the original negative fermion exponent. It is an exact mixed-source identity keeping the entire R_x insertion and every contact. For an actual bounded covariant local fermion source J_y in place of P_y the contact is as in (3) with the opposite sign. No inference that R_x has short **covariance** just because its complete reader is finite.

To incorporate the **same** un-improved E14 gauge part, its symmetric site tensor G_{μμ}(x) is traceless, `Σ_μ G_{μμ}=0` identically. The incoming/outgoing average of original bond gauge T^g_{μμ}(x)= (G_{μμ}(x)+G_{μμ}(x+μ))/2 gives
```
  t^g_tr(x)= (1/4) Σ_μ (τ^+_μ+τ^-_μ−2) G_{μμ}(x).
```
Retain this exact pure difference of gauge tensor components (not generally zero at nonzero k). The Haar diagonal trace t^H_tr,x is the same site-centered average of actual E14 (8); identity-link value −9. Keep its actual centered gauge fluctuation (L² O(β^-1) at strict subpole by local fine plaquette moments). Thus total microscopic site trace has exactly
```
  Cov(T_tr,x,q_y) = m Cov(q_x,q_y) − Cov(r_x,q_y)
        + Cov(t^g_tr(x)+t^H_tr,x,q_y) + δ_xy⟨q_x⟩.    (5)
```
At zero external momentum sum of t^g_tr and the local double commutator term vanishes by periodicity; Haar and Wilson R still present. For a smooth physical test the explicit second differences can be moved by periodic summation onto the test, but the surviving physical normalization and unknown covariance must still be paid. This exact identity does **not** make the microscopic trace equal to m q or to a physical conserved continuum stress trace; a trace anomaly, independent gluon/fermion triplet/sextet renormalization and mass tuning are needed. In particular m/a in physical engineering units need not be a finite tuned mass along strict bare m~−1/β. Even at m=0 the Wilson residual in (1)–(2) remains an actual source. Do not infer H3 or rotational covariance from a trace relation with unpaid terms.

**Checks.** The attached finite algebra verifies (1)–(2), exact complete source contact sign from R102, and independent signed periodic matrix fixture on nonflat adjoint links and original AP seam (no probability claim). No D06 closure, change to score, G or route.
