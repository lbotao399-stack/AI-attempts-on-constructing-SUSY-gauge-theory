import ChargeLimit.HaarColumn
import ChargeLimit.HaarRotation
import ChargeLimit.HaarRight

/-! The three real columns in the ordered product chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

open Thermal.Model (inward)
open Adapter (old)
open Matrix

lemma col0 (u : Vec) : linear ((link u)⁻¹).val u (basis 0) =
    ![Real.cos (u 1) * Real.cos (u 2),-(Real.cos (u 1) * Real.sin (u 2)),Real.sin (u 1)] := by
  apply column _ _ (old 1 (u 1) * old 2 (u 2))
  · intro t
    simp [Chart.line,basis,old_link,old_add]
    group
  rw [inward_mul,rot01,inward_sum,rot02,fixed_axis]
  simp only [Tree.gen,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Complex.ofReal_mul,Complex.ofReal_neg,smul_add,smul_smul]
  congr 2
  congr 1
  ring

lemma col1 (u : Vec) : linear ((link u)⁻¹).val u (basis 1) =
    ![Real.sin (u 2),Real.cos (u 2),0] := by
  apply column _ _ (old 2 (u 2))
  · intro t
    simp [Chart.line,basis,old_link,old_add]
    group
  rw [rot12]
  simp [Tree.gen,Fin.sum_univ_three,smul_add,smul_smul,add_comm]

lemma col2 (u : Vec) : linear ((link u)⁻¹).val u (basis 2) = ![0,0,1] := by
  apply column _ _ 1
  · intro t
    simp [Chart.line,basis,old_link,old_add]
    group
  simp [Tree.gen,Fin.sum_univ_three,inward]

end ChargeLimit.LocalHaar
