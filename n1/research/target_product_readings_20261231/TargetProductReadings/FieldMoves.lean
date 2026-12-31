import TargetProductReadings.SmearedWinding
import TargetProductReadings.FineLaw

/-! Sign under independent translations of all the compact tests in the same expectation. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

def physicalWord (r : Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (f : Fin k → Space → ℂ) : ℂ :=
  expectation (N := r.size) r.beta c (insertions r.mesh r.Z l (covered (lengthOf r) l f))

theorem physical_translate (r : Regulator) (c : SU2 → ℝ)
    (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) (m : Fin k → Winding) :
    physicalWord r c l (fun i y => f i (moveBy (lengthOf r) (m i) y)) =
      (∏ i, paritySign (l i) (m i)) * physicalWord r c l f := by
  unfold physicalWord
  rw [← scale_expectation]
  exact congrArg (expectation (N := r.size) r.beta c) (funext fun U => covered_moved _ _ _ l f m U)

theorem physical_translate_norm (r : Regulator) (c : SU2 → ℝ)
    (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) (m : Fin k → Winding) :
    ‖physicalWord r c l (fun i y => f i (moveBy (lengthOf r) (m i) y))‖ =
      ‖physicalWord r c l f‖ := by
  rw [physical_translate,norm_mul,norm_prod]
  have h (i : Fin k) : ‖paritySign (l i) (m i)‖ = 1 := by
    classical
    unfold paritySign
    split <;> simp
  simp only [h,Finset.prod_const_one,one_mul]

end
end TargetReconstruction.UniformOrder
