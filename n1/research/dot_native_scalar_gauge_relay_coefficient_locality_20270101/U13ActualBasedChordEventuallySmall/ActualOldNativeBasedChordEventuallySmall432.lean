import ActualOldNativeSameBorelFlatFrameZero432
import ActualOldPhysicalCompactCostBorelCore432
/-! Continuity at the exact identity field of the same physical Borel
selected frame, by its actual uniform weak cap, not a new selector. -/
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
open scoped Matrix BigOperators Matrix.Norms.Operator
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
theorem actualOldNativeBasedChordEventuallySmall432 (y:Site M.val)(σ:FrameOrder)(a:ℝ)(ha:0<a):
    ∀ᶠ U:Config N.val in 𝓝 (fun _=>1), ∀i j o,
      chord (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<a:=by
  simp only [Filter.eventually_all]
  intro i j o
  let f:=fun U:Config N.val=>chord (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)
  have hc:Continuous f:=actualOldCompactChordContinuous432.comp (actualOldCompactBasedPairContinuous432 _ _ _ _ _ _)
  have hz:f (fun _=>1)=0:=by
    simp [f,actualOldOrderedCompactBasedPair432,actualOldNativeFramePathGroupFlat432] <;>
      norm_num [chord,fund_one,traceReal,Matrix.trace,Fin.sum_univ_two]
  exact hc.continuousAt.eventually_lt continuousAt_const (by rwa [hz])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBasedChordEventuallySmall432
