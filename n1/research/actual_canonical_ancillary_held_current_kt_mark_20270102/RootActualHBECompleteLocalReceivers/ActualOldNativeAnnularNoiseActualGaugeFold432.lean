import ActualOldNativeAnnularNoiseGaugeReturn432
import ActualOldNativeSameBorelSelectedDQGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
-- The same actual physical DQ rotates back with the inverse adjoint at the
-- true coarse tail (the actual fine root is its center). Same two raw
-- residual endpoints, one fixed gauge and no new derivative fit.
theorem actualOldNativeAnnularNoiseActualGaugeFold432
    (U0 U1:Config N.val)(V:Config M.val)(a:Site M.val→TagA)(β:Link M.val→TagB)
    (hδQ:δQ≤1)(e:Link M.val)(gC:Site M.val→SU2)(gF:Site N.val→SU2)
    (hRoot:gF (fineCenter step.L step.hL hNM e.1)=gC e.1)
    (hδF:0≤δF)(hSmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U0 e.1)(hR:rawSiteOK432 G U0 (advance e.1 e.2))
    (hBond:rawBondOK432 G U0 a e)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (w:ActualFrameInput N.val)(c:Fin 3)(C:ℝ)(hC:0≤C):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U0) step.hL hNM e
    let Q0:=rawPredictor432 G U0 a β hδQ
    let Q1:=rawPredictor432 G U1 a β hδQ
    (∀k:Fin 3,|curvature (actualOldLocalGaugeField432 gC V e*
        (actualOldLocalGaugeField432 gC Q1 e)⁻¹) k-
      curvature (actualOldLocalGaugeField432 gC V e*
        (actualOldLocalGaugeField432 gC Q0 e)⁻¹) k+
      ∑q:ActualOldDirectCol432 N,w q*actualOldDirectProtectedColor432 N
        (actualOldJetGaugeField432 gF U0) (actualOldProtectedRecordGauge432 N gF D)
        (actualOldFrameInputGauge432 gF (actualOldDirectFrameInput432 N q)) k|≤C)→
    |curvature (V e*(Q1 e)⁻¹) c-curvature (V e*(Q0 e)⁻¹) c+
      ∑q:ActualOldDirectCol432 N,w q*actualOldDirectReferenceDQValue432 N U0 D c q|≤3*C:=by
  intro D Q0 Q1 h
  let F0:=fun k:Fin 3=>curvature (actualOldLocalGaugeField432 gC V e*
    (actualOldLocalGaugeField432 gC Q0 e)⁻¹) k
  let F1:=fun k:Fin 3=>curvature (actualOldLocalGaugeField432 gC V e*
    (actualOldLocalGaugeField432 gC Q1 e)⁻¹) k
  let d:=fun k:Fin 3=>fun q:ActualOldDirectCol432 N=>actualOldDirectProtectedColor432 N
    (actualOldJetGaugeField432 gF U0) (actualOldProtectedRecordGauge432 N gF D)
    (actualOldFrameInputGauge432 gF (actualOldDirectFrameInput432 N q)) k
  have hD(q:ActualOldDirectCol432 N):actualOldDirectReferenceDQValue432 N U0 D c q=
    ∑k:Fin 3,adjColor ((gC e.1)⁻¹) c k*d k q:=by
    have hh:=actualOldNativeSameBorelSelectedDQGauge432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn U0 q gF a β hδQ e c hδF hSmall hL hR hBond hMember
    change actualOldDirectReferenceDQValue432 N U0 D c q=
      ∑k:Fin 3,adjColor ((gF (fineCenter step.L step.hL hNM e.1))⁻¹) c k*d k q at hh
    rw [hRoot] at hh
    exact hh
  simp_rw [hD]
  rw [actualOldNativeAnnularNoiseCurvatureGaugeReturn432 gC V Q1 e c,
      actualOldNativeAnnularNoiseCurvatureGaugeReturn432 gC V Q0 e c]
  exact actualOldNativeAnnularNoiseGaugeFold432 ((gC e.1)⁻¹) w F0 F1 d C hC h c
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseActualGaugeFold432
