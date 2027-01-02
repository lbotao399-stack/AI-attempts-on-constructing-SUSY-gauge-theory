import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A rational rotation through the identity, with even real trace. -/
namespace Paper.ConnectedCutoff
open Matrix
open scoped ContDiff Matrix.Norms.L2Operator
noncomputable section

private def gramRotation (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a:ℂ), (b:ℂ); -(b:ℂ), (a:ℂ)]

private theorem gramRotation_mem (a b : ℝ) (h : a^2 + b^2 = 1) :
    gramRotation a b ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hz : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramRotation,Matrix.mul_apply,Fin.sum_univ_two,star_apply] <;>
      first | linear_combination hz | ring
  · rw [det_fin_two]
    simp only [gramRotation,Matrix.cons_val_zero,Matrix.cons_val_one,of_apply]
    linear_combination hz

def gramTurn (t : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨gramRotation ((1-t^2)/(1+t^2)) (2*t/(1+t^2)),gramRotation_mem _ _ (by
    have hp : 0 < 1+t^2 := by positivity
    field_simp
    ring)⟩

theorem gramTurn_trace (t : ℝ) :
    (Matrix.trace (gramTurn t).val).re = 2 * ((1 - t^2)/(1 + t^2)) := by
  rw [two_mul]
  simp only [gramTurn,gramRotation,trace_fin_two_of,Complex.add_re,Complex.ofReal_re]

private theorem gramRotation_decompose (a b : ℝ) :
    gramRotation a b = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      b • !![(0:ℂ),1;-1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramRotation,Complex.real_smul]

theorem gramTurn_smooth : ContDiff ℝ ∞ (fun t : ℝ => (gramTurn t).val) := by
  have hp (t : ℝ) : 1+t^2 ≠ 0 := by positivity
  have hd : ContDiff ℝ ∞ (fun t : ℝ => 1+t^2) := contDiff_const.add (contDiff_id.pow 2)
  have ha : ContDiff ℝ ∞ (fun t : ℝ => (1-t^2)/(1+t^2)) :=
    (contDiff_const.sub (contDiff_id.pow 2)).div hd hp
  have hb : ContDiff ℝ ∞ (fun t : ℝ => 2*t/(1+t^2)) :=
    (contDiff_const.mul contDiff_id).div hd hp
  simp only [gramTurn,gramRotation_decompose]
  exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

end
end Paper.ConnectedCutoff
