import XuGap.CoordinateTurn
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# One plane motion with nonnegative first entry, including the doubly zero case
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {i j k : Fin 4}

theorem givens_values (a b : ℝ) :
    ∃ t : ℝ, 0 ≤ Real.cos t * a + Real.sin t * b ∧ Real.cos t * b - Real.sin t * a = 0 := by
  let z : ℂ := ⟨a,b⟩
  have A : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have B : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  refine ⟨z.arg,?_,?_⟩
  · rw [← A,← B]
    exact add_nonneg (by nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg (Real.cos z.arg))])
      (by nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg (Real.sin z.arg))])
  rw [← A,← B]
  ring

theorem givens_step (hj : (0 : Fin 4) ≠ j) (w : UnitSphere₃) :
    ∃ t : ℝ, 0 ≤ (sphereTurn (coordinateTurn (0,j) t) w).val 0 ∧
      (sphereTurn (coordinateTurn (0,j) t) w).val j = 0 := by
  obtain ⟨t,a,b⟩ := givens_values (w.val 0) (w.val j)
  refine ⟨t,?_⟩
  change 0 ≤ planeMove 0 j t w.val 0 ∧ planeMove 0 j t w.val j = 0
  rw [planeMove_first hj,planeMove_second hj]
  exact ⟨a,b⟩

theorem givens_keep (hk : (0 : Fin 4) ≠ k) (hj : j ≠ k) (w : UnitSphere₃) (t : ℝ) :
    (sphereTurn (coordinateTurn (0,j) t) w).val k = w.val k :=
  planeMove_other hk hj t w.val

#print axioms XuGap.givens_values
#print axioms XuGap.givens_step
#print axioms XuGap.givens_keep

end XuGap
