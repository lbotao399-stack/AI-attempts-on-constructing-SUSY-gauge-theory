import ActualOldNativeAnnularBasedVelocityCore432
import ActualOldBasedVelocityWeakComparison432
import ActualOldFiniteConnectorBank432
import ActualOldNativeAnnularBasedWeakOperatorLinear432
import ActualOldNativeAnnularNormalizedDQLinear432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
local notation "P"=>ActualOldFiniteConnectorBank432 L J
local notation "E"=>P×(Z×Z)
local notation "A0"=>actualOldBasedFlatBank432 (I:=I)
local notation "P0"=>actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J)
local notation "Ybank"=>(fun az:F×Z=>actualOldBasedFrameY432 az.1 az.2)
/-- Quantitative replacement for the original finite bank
epsilon-delta weak DQ completion. Same true input velocity, mean
normalization, flat bank and direction. Constants fixed before
any physical period; weak bank and tangent increments are all
bounded by the same scalar s. -/
theorem actualOldNativeAnnularDQBankLinearThin432
    (hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(M:ℝ)(hM:0≤M)(color:Fin 3):
    let Q:E→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member
    ∃r C:ℝ,0<r∧0≤C∧∀s:ℝ,0≤s→s≤r→∀(AL AR BL BR BL0 BR0:F)(zL zR:Z)(PV PJ PJ0:P),
      ‖AL-A0‖≤s→‖AR-A0‖≤s→‖BL-BL0‖≤s→‖BR-BR0‖≤s→‖zL‖≤s→‖zR‖≤s→
      ‖PV-P0‖≤s→‖PJ-PJ0‖≤s→‖BL0‖≤M→‖BR0‖≤M→‖PJ0‖≤M→
      |actualOldNormalizedMeanDirectionalColor432 Q (PV,(zL,zR))
        (PJ,(actualOldBasedVelocity432 AL BL zL,actualOldBasedVelocity432 AR BR zR)) color-
        actualOldNormalizedMeanDirectionalColor432 Q (P0,(0,0))
        (PJ0,(actualOldBasedVelocity432 A0 BL0 0,actualOldBasedVelocity432 A0 BR0 0)) color|≤C*s:=by
  dsimp only
  let Q:E→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member
  let C0:=‖fderiv ℝ Ybank (A0,0)‖
  have hC0:0≤C0:=norm_nonneg _
  let cap:=1+M+C0*M
  have hcap:0≤cap:=by unfold cap;positivity
  obtain ⟨rH,CH,hrH,hCH,hOp⟩:=actualOldNativeBasedWeakOperatorLinear432 (I:=I)
  obtain ⟨rN,CN,hrN,hCN,hNorm⟩:=actualOldNativeNormalizedMeanDirColorLinearRadius432 Q
    (fun i j=>actualOldFiniteConnectorMeanEntrySmooth432 r0 member i j) (P0,(0,0))
    (by unfold Q;rw [actualOldFiniteConnectorMeanFlat432 hL];exact one_ne_zero) cap hcap color
  let V0:=2*(CH*(M+1)+C0)+2*CH*C0*M
  have hV0:0≤V0:=by unfold V0;positivity
  let r:=min (rH/2) (min rN (min 1 (min (1/(2*(CH+1))) (1/(V0+1)))))
  have hr:0<r:=by unfold r;positivity
  let C:=CN*max 1 V0
  have hC:0≤C:=by unfold C;positivity
  refine ⟨r,C,hr,hC,?_⟩
  intro s hs hsr AL AR BL BR BL0 BR0 zL zR PV PJ PJ0 hAL hAR hBL hBR hzL hzR hPV hPJ hBL0 hBR0 hPJ0
  have hrH':s<rH:=by
    have hh:=hsr.trans (min_le_left _ _ : r≤rH/2)
    linarith
  have hrN':s≤rN:=hsr.trans (min_le_right _ _ |>.trans (min_le_left _ _))
  have hs1:s≤1:=hsr.trans (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_left _ _))
  have hsH:s≤1/(2*(CH+1)):=hsr.trans (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_right _ _) |>.trans (min_le_left _ _))
  have hsV:s≤1/(V0+1):=hsr.trans (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_right _ _) |>.trans (min_le_right _ _))
  have hCHs:CH*s≤1/2:=by
    have hh:2*(CH+1)*s≤1:=by
      have h:= (le_div_iff₀ (by positivity:0<2*(CH+1))).mp hsH
      nlinarith
    nlinarith
  have hVs:V0*s≤1:=by
    have h: s*(V0+1)≤1:=(le_div_iff₀ (by positivity)).mp hsV
    nlinarith
  have hALz:‖(AL,zL)-(A0,0)‖≤s:=by simpa [Prod.sub_def,sub_zero,Prod.norm_def,max_le_iff] using And.intro hAL hzL
  have hARz:‖(AR,zR)-(A0,0)‖≤s:=by simpa [Prod.sub_def,sub_zero,Prod.norm_def,max_le_iff] using And.intro hAR hzR
  have hOL:=hOp AL zL (hALz.trans_lt hrH')
  have hOR:=hOp AR zR (hARz.trans_lt hrH')
  have hBLn:‖BL‖≤M+1:=by
    have hh:=norm_add_le (BL-BL0) BL0
    rw [sub_add_cancel] at hh
    linarith
  have hBRn:‖BR‖≤M+1:=by
    have hh:=norm_add_le (BR-BR0) BR0
    rw [sub_add_cancel] at hh
    linarith
  have hPJn:‖PJ‖≤M+1:=by
    have hh:=norm_add_le (PJ-PJ0) PJ0
    rw [sub_add_cancel] at hh
    linarith
  let vL:=actualOldBasedVelocity432 AL BL zL
  let vR:=actualOldBasedVelocity432 AR BR zR
  let vL0:=actualOldBasedVelocity432 A0 BL0 0
  let vR0:=actualOldBasedVelocity432 A0 BR0 0
  have hVL:‖vL-vL0‖≤V0*s:=by
    have hh:=actualOldBasedVelocityWeakComparison432 AL BL BL0 zL (CH*s) (by positivity) hCHs
      (hOL.1.trans (mul_le_mul_of_nonneg_left hALz hCH))
      (hOL.2.trans (mul_le_mul_of_nonneg_left hALz hCH))
    change ‖vL-vL0‖≤2*(CH*s*‖BL‖+C0*‖BL-BL0‖)+2*(CH*s)*C0*‖BL0‖ at hh
    refine hh.trans ?_
    have h1:=mul_le_mul_of_nonneg_left hBLn (show 0≤CH*s by positivity)
    have h2:=mul_le_mul_of_nonneg_left hBL hC0
    have h3:=mul_le_mul_of_nonneg_left hBL0 (show 0≤2*(CH*s)*C0 by positivity)
    unfold V0
    nlinarith
  have hVR:‖vR-vR0‖≤V0*s:=by
    have hh:=actualOldBasedVelocityWeakComparison432 AR BR BR0 zR (CH*s) (by positivity) hCHs
      (hOR.1.trans (mul_le_mul_of_nonneg_left hARz hCH))
      (hOR.2.trans (mul_le_mul_of_nonneg_left hARz hCH))
    change ‖vR-vR0‖≤2*(CH*s*‖BR‖+C0*‖BR-BR0‖)+2*(CH*s)*C0*‖BR0‖ at hh
    refine hh.trans ?_
    have h1:=mul_le_mul_of_nonneg_left hBRn (show 0≤CH*s by positivity)
    have h2:=mul_le_mul_of_nonneg_left hBR hC0
    have h3:=mul_le_mul_of_nonneg_left hBR0 (show 0≤2*(CH*s)*C0 by positivity)
    unfold V0
    nlinarith
  have hVL0:‖vL0‖≤C0*M:=(actualOldBasedFlatVelocityNorm432 BL0).trans (mul_le_mul_of_nonneg_left hBL0 hC0)
  have hVR0:‖vR0‖≤C0*M:=(actualOldBasedFlatVelocityNorm432 BR0).trans (mul_le_mul_of_nonneg_left hBR0 hC0)
  have hVLn:‖vL‖≤C0*M+1:=by
    have hh:=norm_add_le (vL-vL0) vL0
    rw [sub_add_cancel] at hh
    linarith
  have hVRn:‖vR‖≤C0*M+1:=by
    have hh:=norm_add_le (vR-vR0) vR0
    rw [sub_add_cancel] at hh
    linarith
  have hx:‖((PV,(zL,zR)):E)-(P0,(0,0))‖≤s:=by
    simp only [Prod.sub_def,sub_zero,Prod.norm_def,max_le_iff]
    exact ⟨hPV,hzL,hzR⟩
  have hv:‖((PJ,(vL,vR)):E)-(PJ0,(vL0,vR0))‖≤max 1 V0*s:=by
    simp only [Prod.sub_def,Prod.norm_def,max_le_iff]
    refine ⟨hPJ.trans ?_,hVL.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs),
      hVR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)⟩
    simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) V0) hs
  have hvb:‖((PJ,(vL,vR)):E)‖≤cap:=by
    simp only [Prod.norm_def,max_le_iff]
    dsimp [cap]
    exact ⟨hPJn.trans (by linarith [mul_nonneg hC0 hM]),hVLn.trans (by linarith),hVRn.trans (by linarith)⟩
  have hv0b:‖((PJ0,(vL0,vR0)):E)‖≤cap:=by
    simp only [Prod.norm_def,max_le_iff]
    dsimp [cap]
    exact ⟨hPJ0.trans (by linarith [mul_nonneg hC0 hM]),hVL0.trans (by linarith),hVR0.trans (by linarith)⟩
  refine (hNorm _ _ _ (hx.trans hrN') hvb hv0b).trans ?_
  unfold C
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hCN
  exact max_le (hx.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) V0) hs)) hv
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAnnularDQBankLinearThin432
