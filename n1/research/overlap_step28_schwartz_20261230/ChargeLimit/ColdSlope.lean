import ChargeLimit.GibbsConcentration

/-! The cutoff contribution is affine in the inverse temperature parameter and has a uniform quadratic envelope. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def slope (c : SU2 → ℝ) (X : Field N) :=
  ∑ p ∈ faces N, -Real.log (c (loop (read p X)))

lemma split_action (c : SU2 → ℝ) (s : ℝ) (X : Field N) :
    action c s X = Tree.wilson (field X) + s * slope c X := by
  rw [← classical c X,action,action,slope,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [atom,window]
  ring

lemma split_cost (c : SU2 → ℝ) (s : ℝ) (X : Field N) :
    action c s X - action c s (0:Field N) =
      Tree.wilson (field X) + s * (slope c X - slope c (0:Field N)) := by
  have h : Tree.wilson (field (0:Field N)) = 0 := by rw [← classical c _,zero_action]
  rw [split_action,split_action,h]
  ring

theorem small_slope (hx : ‖X‖ ≤ L.radius) :
    |slope c X - slope c (0:Field N)| ≤ L.C / L.radius * sq X := by
  have hp := L.growth (le_of_eq (abs_of_pos L.pos)) hx
  have hn := L.growth (s := -L.radius) (by rw [abs_neg,abs_of_pos L.pos]) hx
  rw [split_cost] at hp hn
  rw [div_mul_eq_mul_div,le_div_iff₀ L.pos,← abs_of_pos L.pos,← abs_mul,abs_le]
  constructor <;> linarith [Optimum.nonnegative (field X)]

end Bounds

end ChargeLimit.Chart
