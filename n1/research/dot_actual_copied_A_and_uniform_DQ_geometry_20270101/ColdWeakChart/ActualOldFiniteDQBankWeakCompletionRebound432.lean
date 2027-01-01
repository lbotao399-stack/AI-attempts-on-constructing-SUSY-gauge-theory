import ActualOldFiniteConnectorDQWeakRadiusRebound432
import ActualOldBasedVelocityWeakComparison432
/-! Uniform before-period weak DQ comparison of the actual finite pair
and connector bank data. All flat tangent banks may vary under a fixed
norm cap, so this is a neighbourhood of a family of directions rather
than continuity at one fitted column. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I
local notation "P" => ActualOldFiniteConnectorBank432 L J
local notation "E" => P×(Z×Z)
local notation "A0" => actualOldBasedFlatBank432 (I:=I)
local notation "P0" => actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J)
local notation "Ybank" => (fun az:F×Z=>actualOldBasedFrameY432 az.1 az.2)
local notation "C0" => ‖fderiv ℝ Ybank (A0,0)‖

theorem actualOldBasedFlatVelocityNorm432(B:F):
    ‖actualOldBasedVelocity432 A0 B 0‖≤C0*‖B‖:=by
  have hv0:(frameH0 (I:=I))⁻¹=frameH0Inverse:=Matrix.inv_eq_right_inv frameH0RightInverse
  unfold actualOldBasedVelocity432 actualOldBasedInputSlope432
  rw [actualOldBasedFlatJacobianEqH0432,hv0,norm_neg]
  apply (Matrix.linfty_opNorm_mulVec _ _).trans
  rw [actualOldFrameH0InverseNorm432,one_mul]
  have h:‖(fderiv ℝ Ybank (A0,0)) (B,0)‖≤C0*‖(B,(0:Z))‖:=
    (fderiv ℝ Ybank (A0,0)).le_opNorm _
  simpa [Prod.norm_def] using h

theorem actualOldFiniteDQBankWeakCompletion432
    (hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(M ε:ℝ)(hM:0≤M)(hε:0<ε)(color:Fin 3):
    let Q:E→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member
    ∃δ:ℝ,0<δ∧∀(AL AR BL BR BL0 BR0:F)(zL zR:Z)(PV PJ PJ0:P),
      ‖AL-A0‖<δ→‖AR-A0‖<δ→‖BL-BL0‖<δ→‖BR-BR0‖<δ→‖zL‖<δ→‖zR‖<δ→
      ‖PV-P0‖<δ→‖PJ-PJ0‖<δ→‖BL0‖≤M→‖BR0‖≤M→‖PJ0‖≤M→
      |actualOldNormalizedMeanDirectionalColor432 Q (PV,(zL,zR))
        (PJ,(actualOldBasedVelocity432 AL BL zL,actualOldBasedVelocity432 AR BR zR)) color-
        actualOldNormalizedMeanDirectionalColor432 Q (P0,(0,0))
        (PJ0,(actualOldBasedVelocity432 A0 BL0 0,actualOldBasedVelocity432 A0 BR0 0)) color|<ε:=by
  dsimp only
  let Q:E→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member
  let C:=C0
  let cap:=1+M+C*M
  have hC:0≤C:=norm_nonneg _
  obtain ⟨r,hr,hR⟩:=actualOldFiniteConnectorDQWeakRadius432 hL r0 member cap ε hε color
  let T:=1+M+C+C*M
  have hT:1≤T:=by dsimp [T];nlinarith [mul_nonneg hC hM]
  let u:=min r 1
  have hu:0<u:=lt_min hr (by norm_num)
  let s:=u/(10*T)
  have hs:0<s:=div_pos hu (by positivity)
  have hsT:s*T=u/10:=by dsimp [s];field_simp
  have hs1:s≤1/2:=by
    have h1:s≤s*T:=by nlinarith [mul_le_mul_of_nonneg_left hT hs.le]
    have hu1:u≤1:=min_le_right _ _
    linarith
  have hsu:s≤u/10:=by
    have h1:s≤s*T:=by nlinarith [mul_le_mul_of_nonneg_left hT hs.le]
    linarith
  obtain ⟨ρ,hρ,hρprop⟩:=actualOldBasedWeakOperatorRadius432 (I:=I) s hs
  refine ⟨min ρ s,lt_min hρ hs,?_⟩
  intro AL AR BL BR BL0 BR0 zL zR PV PJ PJ0 hAL hAR hBL hBR hzL hzR hPV hPJ hBL0 hBR0 hPJ0
  have hVL:=hρprop AL zL (hAL.trans_le (min_le_left _ _)) (hzL.trans_le (min_le_left _ _))
  have hVR:=hρprop AR zR (hAR.trans_le (min_le_left _ _)) (hzR.trans_le (min_le_left _ _))
  let vL:=actualOldBasedVelocity432 AL BL zL
  let vR:=actualOldBasedVelocity432 AR BR zR
  let vL0:=actualOldBasedVelocity432 A0 BL0 0
  let vR0:=actualOldBasedVelocity432 A0 BR0 0
  have hBLn:‖BL‖≤M+1:=by
    have h:=norm_add_le (BL-BL0) BL0
    rw [sub_add_cancel] at h
    have hBLs:=hBL.trans_le (min_le_right ρ s)
    linarith
  have hBRn:‖BR‖≤M+1:=by
    have h:=norm_add_le (BR-BR0) BR0
    rw [sub_add_cancel] at h
    have hBRs:=hBR.trans_le (min_le_right ρ s)
    linarith
  have hL:‖vL-vL0‖≤u/5:=by
    have hh:=actualOldBasedVelocityWeakComparison432 AL BL BL0 zL s hs.le hs1 hVL.1 hVL.2
    change ‖vL-vL0‖≤2*(s*‖BL‖+C*‖BL-BL0‖)+2*s*C*‖BL0‖ at hh
    have h1:=mul_le_mul_of_nonneg_left hBLn hs.le
    have h2:=mul_le_mul_of_nonneg_left (hBL.trans_le (min_le_right ρ s)).le hC
    have h3:=mul_le_mul_of_nonneg_left hBL0 (show 0≤2*s*C by positivity)
    exact hh.trans (by dsimp [T] at hsT; nlinarith)
  have hRr:‖vR-vR0‖≤u/5:=by
    have hh:=actualOldBasedVelocityWeakComparison432 AR BR BR0 zR s hs.le hs1 hVR.1 hVR.2
    change ‖vR-vR0‖≤2*(s*‖BR‖+C*‖BR-BR0‖)+2*s*C*‖BR0‖ at hh
    have h1:=mul_le_mul_of_nonneg_left hBRn hs.le
    have h2:=mul_le_mul_of_nonneg_left (hBR.trans_le (min_le_right ρ s)).le hC
    have h3:=mul_le_mul_of_nonneg_left hBR0 (show 0≤2*s*C by positivity)
    exact hh.trans (by dsimp [T] at hsT; nlinarith)
  have hL0:‖vL0‖≤C*M:=(actualOldBasedFlatVelocityNorm432 BL0).trans (mul_le_mul_of_nonneg_left hBL0 hC)
  have hR0:‖vR0‖≤C*M:=(actualOldBasedFlatVelocityNorm432 BR0).trans (mul_le_mul_of_nonneg_left hBR0 hC)
  have hLn:‖vL‖≤C*M+1:=by
    have h:=norm_add_le (vL-vL0) vL0
    rw [sub_add_cancel] at h
    have hu1:u≤1:=min_le_right _ _
    linarith
  have hRn:‖vR‖≤C*M+1:=by
    have h:=norm_add_le (vR-vR0) vR0
    rw [sub_add_cancel] at h
    have hu1:u≤1:=min_le_right _ _
    linarith
  have hPJn:‖PJ‖≤M+1:=by
    have h:=norm_add_le (PJ-PJ0) PJ0
    rw [sub_add_cancel] at h
    have hs':=hPJ.trans_le (min_le_right ρ s)
    linarith
  have hsr:s<r:=by
    have hur:u≤r:=min_le_left _ _
    linarith
  have hur:u≤r:=min_le_left _ _
  have hx:‖((PV,(zL,zR)):E)-(P0,(0,0))‖<r:=by
    simp only [Prod.sub_def,sub_zero,Prod.norm_def,max_lt_iff]
    exact ⟨hPV.trans_le (min_le_right _ _) |>.trans hsr,
      hzL.trans_le (min_le_right _ _) |>.trans hsr,hzR.trans_le (min_le_right _ _) |>.trans hsr⟩
  have hv:‖((PJ,(vL,vR)):E)-(PJ0,(vL0,vR0))‖<r:=by
    simp only [Prod.sub_def,Prod.norm_def,max_lt_iff]
    exact ⟨hPJ.trans_le (min_le_right _ _) |>.trans hsr,hL.trans_lt (by linarith),hRr.trans_lt (by linarith)⟩
  have hvb:‖((PJ,(vL,vR)):E)‖≤cap:=by
    simp only [Prod.norm_def,max_le_iff]
    dsimp [cap]
    exact ⟨hPJn.trans (by linarith [mul_nonneg hC hM]),hLn.trans (by linarith),hRn.trans (by linarith)⟩
  have hv0b:‖((PJ0,(vL0,vR0)):E)‖≤cap:=by
    simp only [Prod.norm_def,max_le_iff]
    dsimp [cap]
    exact ⟨hPJ0.trans (by linarith [mul_nonneg hC hM]),hL0.trans (by linarith),hR0.trans (by linarith)⟩
  exact hR _ _ _ hx hv hvb hv0b
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteDQBankWeakCompletion432
