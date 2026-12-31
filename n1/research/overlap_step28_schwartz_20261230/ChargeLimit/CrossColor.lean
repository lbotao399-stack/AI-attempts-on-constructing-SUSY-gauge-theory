import ChargeLimit.CrossLoop

/-! Wilson control of every color of the literal four-loop curvature,
including degenerate planes. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Clover (ori color curvature loop)

lemma ori_norm (r : Bool) : ‖ori r‖ = 1 := by cases r <;> simp [ori]

lemma color_bound (g : SU2) (a : Fin 3) : ‖color g a‖ ≤ Paper.size g := by
  rw [color,Plaquette.component_formula,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  refine le_trans ?_ (Contact.energy_upper g)
  rw [← Plaquette.component_sq]
  exact Finset.single_le_sum (f:=fun b => (Plaquette.component g b)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem small {U : GaugeField N} (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0)
    (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    ‖curvature U x i j a‖ ≤ 1/1000 := by
  by_cases h : i = j
  · rw [h,Clover.self_zero,norm_zero]
    norm_num
  have h' (s t : Bool) : ‖ori s * ori t * color (loop U x i j s t) a‖ ≤ 1/1000 := by
    rw [norm_mul,norm_mul,ori_norm,ori_norm,one_mul,one_mul]
    exact (color_bound _ a).trans (loop_small hc hu x h s t)
  rw [curvature,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun t _ => h' s t))) (norm_nonneg _)).trans ?_
  norm_num

end ChargeLimit.Cross
