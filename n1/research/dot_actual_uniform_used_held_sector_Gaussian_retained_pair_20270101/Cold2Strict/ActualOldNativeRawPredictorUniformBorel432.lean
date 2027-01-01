import ActualOldNativeRawSameLawBorelPredictor432
import ActualOldNativeRawSiteOKUniformUnique432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
open Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section

/-! One positive threshold chosen before any roster, scale or volume. -/
def actualOldNativeRawBorelUniformRadius432:ℝ:=
  Classical.choose actualOldNativeUniformThresholdChoose432
def actualOldNativeRawBorelUniformThreshold432:ℝ:=
  Classical.choose (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
theorem actualOldNativeRawBorelUniformThresholdSpec432:
    0<actualOldNativeRawBorelUniformRadius432 ∧ 0<actualOldNativeRawBorelUniformThreshold432 ∧
      (∀ε:ℝ,0≤ε→ε≤actualOldNativeRawBorelUniformThreshold432→3*ε<1∧
        ε<actualOldNativeRawBorelUniformRadius432∧
        actualOldNativeUniformLogBound432 ε<actualOldNativeRawBorelUniformRadius432∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<actualOldNativeRawBorelUniformRadius432→
      ‖z‖<actualOldNativeRawBorelUniformRadius432→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=
  Classical.choose_spec (Classical.choose_spec actualOldNativeUniformThresholdChoose432)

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
variable (a:Site M.val→TagA)
theorem actualOldNativeRawPredictorUniformBorel432(b:Link M.val→TagB)(hδ:(G).δQ≤1)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    Measurable (fun U:Config N.val=>rawPredictor432 G U a b hδ):=by
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hF hFsmall
  apply actualOldNativeRawPredictorFromUniqueBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδ
  intro y U hOK h k hr kr hh hk
  exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
    hF actualOldNativeRawBorelUniformRadius432 hερ hsmall hBρ hBπ (hs.2.2.2 I) hOK h k hr kr hh hk
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBorelUniformThresholdSpec432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPredictorUniformBorel432
