import ActualOldNativeFrameGlobalMinL1_432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


theorem actualOldNativeRawProtectedFrameL1432
    (U:Config N.val)(a:Site M.val→TagA)(g:Site N.val→SU2)
    (y:Site M.val)(hOK:rawSiteOK432 G U y):
    ∃c:SU2,∑i:I,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)≤
      64*((Fintype.card I:ℝ)⁻¹*actualOldPairChordTotal432
        (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder)):=by
  classical
  let Ug:=actualOldLocalGaugeField432 g U
  let h:=actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g y (rawRootedMin432 G U y)
  have hm:=actualOldNativeSharedRawRootedMinGaugeCandidate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
  let w:=actualOldUniformReference432 FrameOrder
  have hw:∀o,0≤w o:=actualOldUniformReferenceNonneg432 _
  have hs:∑o,w o=1:=actualOldUniformReferenceUnit432 _
  obtain ⟨c,hc⟩:=actualOldGlobalFrameL1_432 (rawPair432 G Ug y) w hw hs actualOldNativeRawReverseOrderEquiv432
    (actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn Ug y)
    (fun _=>rfl)
    (actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn Ug y)
    h hm.2
  refine ⟨(g ((G).site y ((G).root y)))⁻¹*c,?_⟩
  have he:∀i:I,
    (((g ((G).site y ((G).root y)))⁻¹*c)⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)=c⁻¹*h i:=by
    intro i
    unfold rawSelectedFrame432 h actualOldNativeSharedRawFrameGauge432
    rw [if_pos hOK]
    group
  simp_rw [he]
  exact hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawProtectedFrameL1432
