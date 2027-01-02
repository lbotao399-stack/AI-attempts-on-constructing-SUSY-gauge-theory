import Step05ActualNativeActualLocalWeakInside432
import ActualOldPhysicalCompactCostBorelCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


/-! At any genuinely weak physical U0, choose IFT at its ACTUAL
same Borel bank/log (not a fixed-I radius about flat). Uniform H0
chart injectivity compares every nearby actual Borel log to this
local smooth ψ. The needed weak radius is entirely cardinal-uniform;
only the open differentiability neighborhood may depend on U0. -/
include axialDecode member decode δF δQ Cn in
theorem rawTopNativeActualStrictWeakPairNeighborhood432(y:Site M.val)(U0:Config N.val)(ε:ℝ)
    (hW:∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U0
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<ε):
    ∀ᶠ U in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε:=by
  have he:∀ᶠ U:Config N.val in 𝓝 U0,∀σ:FrameOrder,∀i j o,
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<ε:=by
    simp only [Filter.eventually_all]
    intro σ i j o
    have hc:=actualOldCompactChordContinuous432.comp
      (actualOldCompactBasedPairContinuous432 (fineCenter step.L step.hL hNM y) T.lift σ i j o)
    exact hc.continuousAt.eventually_lt continuousAt_const (hW σ i j o)
  filter_upwards [he] with U hU
  exact fun σ i j o=>(hU σ i j o).le
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualStrictWeakPairNeighborhood432
