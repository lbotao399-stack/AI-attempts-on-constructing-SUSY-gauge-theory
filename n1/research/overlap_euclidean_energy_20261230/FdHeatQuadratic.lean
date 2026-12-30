import FdHeatSymbol

/-!
# A uniform quadratic error for the thermally damped translation character
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

open GoT.CalculusLaws

theorem remainder (x p : E4) : ‖character x p - 1 - phase x p‖ ≤ 3 * ‖phase x p‖ ^ 2 := by
  rcases le_total ‖phase x p‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · have r := (norm_sub_le (character x p - 1) (phase x p)).trans
      (add_le_add_right (norm_sub_le _ _) _)
    rw [character_norm,norm_one] at r
    nlinarith

theorem weighted_remainder {t : ℝ} (h : 0 < t) (x : E4) {p : E4} (k : p ∈ forwardCone) :
    ‖(character x p - 1 - phase x p) * heat t p‖ ≤
      (3 * (4 * (t/2)⁻¹) ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_mul,half_heat t p,norm_mul]
  refine (mul_le_mul_of_nonneg_right (remainder x p) (by positivity)).trans ?_
  have a := pow_le_pow_left₀ (by positivity) (phase_heat (half_pos h) x k) 2
  calc _ = 3 * (‖phase x p‖ * ‖heat (t/2) p‖) ^ 2 := by ring
       _ ≤ 3 * (4 * ‖x‖ * (t/2)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left a (by norm_num)
       _ = _ := by ring

#print axioms FieldReconstruction.remainder
#print axioms FieldReconstruction.weighted_remainder
end FieldReconstruction
