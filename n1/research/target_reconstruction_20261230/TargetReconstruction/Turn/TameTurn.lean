import TargetReconstruction.Turn.Nodes

/-! # A quarter turn preserves tame observables -/

namespace TargetReconstruction
open MeasureTheory Paper
noncomputable section

theorem quarterTame : QuarterTame := by
  intro N i j X hX r
  have hm : Measurable (quarterLinks (N := N) i j) := by
    apply measurable_pi_lambda
    intro e
    by_cases h : e.2 = j
    · simp only [quarterLinks, if_pos h]
      exact (measurable_pi_apply _).inv
    · simp only [quarterLinks, if_neg h]
      exact measurable_pi_apply _
  obtain ⟨h, C, hC⟩ := hX (r.comp (quarterGluino i j).toLinearMap)
  exact ⟨h.comp hm, C, fun U => hC (quarterLinks i j U)⟩

end
end TargetReconstruction
