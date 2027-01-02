import ActualOldNativeRawBasedMinUnique432
import ActualOldNativeRawBondPassFromPathChord432
import ActualOldNativeAllOrdersBasedChordFromLocalGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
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
variable (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
local notation "Ug"=>actualOldLocalGaugeField432 g U
local notation "H"=>fun (y:Site M.val) (i:I)=>actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
  g y (rawSelectedFrame432 G U a y) i
local notation "rev"=>actualOldNativeRawReverseOrderEquiv432


/-- Literal all-order based compact chord tests are exactly the
original successful raw site test. No selected mean or uniqueness
hypothesis is needed for this implication. -/
theorem actualOldNativeRawSiteFromStrictAllOrderChord432
    (y:Site M.val)(ε:ℝ)(hε:ε≤δF)
    (hW:∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<ε):
    rawSiteOK432 G U y:=by
  intro i j o σ
  have h:=hW σ i j o
  rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ] at h
  exact h.trans_le hε
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteFromStrictAllOrderChord432
