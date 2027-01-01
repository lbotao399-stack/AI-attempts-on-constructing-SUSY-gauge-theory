import ActualOldNativeFallbackFrameCommonPair432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
set_option maxHeartbeats 1200000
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



/-- Global extension of the actual selected local frame, only
used for chord transport on its own physical patch. -/
def actualOldNativeSelectedFramePatchExtension432
    (U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(x:Site N.val):SU2:=
  if h:∃i:I,(G).site y i=x then rawSelectedFrame432 G U a y (Classical.choose h) else 1

theorem actualOldNativeSelectedFramePatchRead432
    (U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(hSite:Function.Injective ((G).site y))(i:I):
    actualOldNativeSelectedFramePatchExtension432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y ((G).site y i)=
      rawSelectedFrame432 G U a y i:=by
  unfold actualOldNativeSelectedFramePatchExtension432
  have he:∃j:I,(G).site y j=(G).site y i:=⟨i,rfl⟩
  rw [dif_pos he,hSite (Classical.choose_spec he)]

theorem actualOldNativeRawSelectedTwoFrameL1432
    (U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(g:Site N.val→SU2)
    (hSite:Function.Injective ((G).site y)):
    let H:=actualOldNativeSelectedFramePatchExtension432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y
    let w:=actualOldUniformReference432 FrameOrder
    ∃c:SU2,∑i:I,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)≤
      (Fintype.card I:ℝ)⁻¹*
      (actualOldPairChordTotal432 (rawPair432 G (actualOldLocalGaugeField432 H U) y) w+
       actualOldPairChordTotal432 (rawPair432 G (actualOldLocalGaugeField432 g U) y) w):=by
  classical
  intro H w
  obtain ⟨c,hc⟩:=actualOldFallbackTwoFrameL1_432 (rawPair432 G U y) w
    (actualOldUniformReferenceNonneg432 FrameOrder) (actualOldUniformReferenceUnit432 FrameOrder)
    (rawSelectedFrame432 G U a y) (fun i=>g ((G).site y i))
  have hH:∀i j o,rawPair432 G (actualOldLocalGaugeField432 H U) y i j o=
      rawSelectedFrame432 G U a y i*rawPair432 G U y i j o*(rawSelectedFrame432 G U a y j)⁻¹:=by
    intro i j o
    have he:=actualOldNativeSharedRawPairGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn H U y i j o
    have hread (k:I):H ((G).site y k)=rawSelectedFrame432 G U a y k:=
      actualOldNativeSelectedFramePatchRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y hSite k
    rw [hread i,hread j] at he
    exact he
  have hg:∀i j o,rawPair432 G (actualOldLocalGaugeField432 g U) y i j o=
      g ((G).site y i)*rawPair432 G U y i j o*(g ((G).site y j))⁻¹:=
       actualOldNativeSharedRawPairGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
  refine ⟨c,?_⟩
  unfold actualOldPairChordTotal432 at hc ⊢
  simp_rw [hH,hg]
  exact hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedTwoFrameL1432
