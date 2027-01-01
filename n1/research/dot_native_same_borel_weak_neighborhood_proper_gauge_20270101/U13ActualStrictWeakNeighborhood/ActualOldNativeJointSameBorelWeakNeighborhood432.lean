import ActualOldNativeJointSameBorelWeakGiven432
/-! Actual same chosen Borel frame weak finite bank enters a fixed
ambient local uniqueness chart at radius chosen before physical volume. -/
noncomputable section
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
local notation "F"=>ActualOldBasedMatrixBank432 I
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
include axialDecode member decode δF δQ Cn in
theorem actualOldNativeJointSameBorelWeakNeighborhood432 (y:Site M.val)(U0:Config N.val)(ε:ℝ)
    (hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hW:∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U0
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<ε)
    (ψ:F→Z)(hRad:∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432‖≤ε→
      ‖z‖≤3*actualOldNativeUniformLogBound432 ε→actualOldBasedFrameY432 A z=0→ψ A=z):
    ∀ᶠ U in 𝓝 U0,ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U)=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y:=by
  have he:∀ᶠ U:Config N.val in 𝓝 U0,∀σ:FrameOrder,∀i j o,
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<ε:=by
    simp only [Filter.eventually_all]
    intro σ i j o
    have hc:=actualOldCompactChordContinuous432.comp
      (actualOldCompactBasedPairContinuous432 (fineCenter step.L step.hL hNM y) T.lift σ i j o)
    exact hc.continuousAt.eventually_lt continuousAt_const (hW σ i j o)
  filter_upwards [he] with U hU
  exact actualOldNativeJointSameBorelWeakGiven432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y U ε
    hε hεδ hεu hsmall (fun σ i j o=>(hU σ i j o).le) ψ hRad
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeJointSameBorelWeakNeighborhood432
