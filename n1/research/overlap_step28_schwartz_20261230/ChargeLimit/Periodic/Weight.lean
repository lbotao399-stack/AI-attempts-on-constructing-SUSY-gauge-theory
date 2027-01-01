import ChargeLimit.Periodic.Slot

/-! The diagonal energy weight includes the zero momentum and controls each lattice derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K L : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}

def weight (h : ℝ) (u : Space) := Real.sqrt (denom 1 h u)

lemma weight_sq (h : ℝ) (u : Space) : weight h u ^ 2 = denom 1 h u :=
  Real.sq_sqrt (add_nonneg (lap_nonnegative _ _) (sq_nonneg _))

lemma mass_le (h : ℝ) (u : Space) : h ≤ weight h u := by
  have ht := lap_nonnegative 1 u
  have hh := weight_sq h u
  rw [denom] at hh
  nlinarith [show 0 ≤ weight h u from Real.sqrt_nonneg _]

lemma weight_pos (hh : 0 < h) (u : Space) : 0 < weight h u := hh.trans_le (mass_le _ _)

lemma squares (u : Space) : ∑ a, ‖diff 1 u a‖^2 = lap 1 u := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← diff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl

lemma edge_le (u : Space) (i : Fin 4) : ‖diff 1 u i‖^2 ≤ lap 1 u := by
  rw [← squares]
  exact Finset.single_le_sum (f:=fun a => ‖diff 1 u a‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

lemma diff_le (h : ℝ) (u : Space) (i : Fin 4) : ‖diff 1 u i‖ ≤ weight h u := by
  apply le_of_sq_le_sq _ (show 0 ≤ weight h u from Real.sqrt_nonneg _)
  rw [weight_sq,denom]
  exact (edge_le u i).trans (le_add_of_nonneg_right (sq_nonneg h))

lemma outer_le (u : Space) (i j : Fin 4) : ‖outer 1 u i j‖ ≤ lap 1 u := by
  simp only [outer,of_apply,norm_mul,norm_star]
  nlinarith [edge_le u i,edge_le u j,sq_nonneg (‖diff 1 u i‖ - ‖diff 1 u j‖)]

end ChargeLimit.VectorLoop.WindowBound
