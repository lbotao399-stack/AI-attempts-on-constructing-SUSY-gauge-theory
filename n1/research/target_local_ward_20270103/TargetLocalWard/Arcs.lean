import Paper.Vary
import Paper.Gauge

/-! Coordinate rotations in the fundamental representation of the paper. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open Matrix

theorem inverse_arc (a : Fin 3) (s : ℝ) : (arc a s)⁻¹ = arc a (-s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← arc_add,add_neg_cancel,arc_zero]

theorem cross (a b : Fin 3) (h : a ≠ b) : pauli a * pauli b = -(pauli b * pauli a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> first | contradiction | skip
  all_goals fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

def pole (a : Fin 3) := arc a (Real.pi / 2)

theorem pole_val (a : Fin 3) : (pole a).val = Complex.I • pauli a := by
  simp [pole,arc,Real.sin_pi_div_two,Real.cos_pi_div_two]

def reflectAxis (a b : Fin 3) (s : ℝ) : ℝ := if a = b then s else -s

theorem pass_arc (a b : Fin 3) (s : ℝ) :
    pole a * arc b s = arc b (reflectAxis a b s) * pole a := by
  by_cases h : a = b
  · subst b
    simp only [pole,reflectAxis,if_true,← arc_add,add_comm (Real.pi / 2)]
  · apply Subtype.ext
    change (pole a).val * (arc b s).val = (arc b (reflectAxis a b s)).val * (pole a).val
    rw [pole_val]
    simp only [arc,reflectAxis,if_neg h,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
      mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,cross a b h]
    module

end
end TargetLocalWard

#print axioms TargetLocalWard.inverse_arc
#print axioms TargetLocalWard.cross
#print axioms TargetLocalWard.pole
#print axioms TargetLocalWard.pole_val
#print axioms TargetLocalWard.reflectAxis
#print axioms TargetLocalWard.pass_arc
