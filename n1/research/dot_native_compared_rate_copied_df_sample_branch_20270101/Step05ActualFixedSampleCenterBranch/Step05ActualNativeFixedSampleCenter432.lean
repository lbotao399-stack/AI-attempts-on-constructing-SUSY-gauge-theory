import Step05UnifiedPhysicalCenter432
import Step05ActualNativeLocalOuterCompositionPrice432

/-! Fixed finite sample-log input for the exact original center.
One radius and one implicit branch are chosen solely from the literal
draw type, before physical period. This is the same center equation and
uniqueness, with physical reentry proved separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators ContDiff Topology
open Filter

variable {D:Type}[Fintype D][Nonempty D]
local notation "V" => Fin 3→ℝ
local notation "S" => D→V

def rawTopNativeFixedSampleExp432(v:S)(d:D):SU2:=actualFrameExpGroup (v d)

theorem rawTopNativeFixedSampleCenter432:
    ∃rad:ℝ,0<rad∧∃ψ:S→V,ψ 0=0∧ContDiffAt ℝ ⊤ ψ 0∧
      (∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (ψ v))∧
        ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (ψ v)):=by
  have h0:∀d:D,rawTopNativeFixedSampleExp432 (0:S) d=1:=by
    intro d
    exact actualOldFrameExpZero432
  have hQ:∀d:D,∀i j:Fin 2,ContDiffAt ℝ ⊤ (fun v:S=>fundamental (rawTopNativeFixedSampleExp432 v d) i j) 0:=by
    intro d i j
    have h:ContDiff ℝ ⊤ (fun v:V=>fundamental (actualFrameExpGroup v) i j):=by
      simp only [actualFrameExpGroupMatrix]
      exact actualFrameExpEntrySmooth432 i j
    exact h.contDiffAt.comp 0 ((ContinuousLinearMap.proj d : S→L[ℝ]V).contDiff.contDiffAt)
  exact actualOldCompactCenterSmallUnique432 rawTopNativeFixedSampleExp432 0 h0 hQ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedSampleCenter432
