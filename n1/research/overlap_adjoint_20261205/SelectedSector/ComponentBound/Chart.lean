import ComponentBound.Support

/-! Account for every frozen normalized scalar against the real-part comparison. Three real directions are charged per link, even when the Gaussian array is empty. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ENNReal
variable {β : ℂ} {g K R M D u v : ℝ} {n d r : ℕ}

open SeedBudget (chart deficit chart_norm)
variable {j : ℝ}

theorem chart_ratio (hp : 0 < β.re) (hj : 0 < j) :
    ‖(chart j β)⁻¹‖ / ‖(chart j (β.re:ℂ))⁻¹‖ = (‖β‖/β.re)^(3/2:ℝ) := by
  rw [chart_norm hj,chart_norm hj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  unfold deficit
  rw [mul_div_mul_right _ _ (by positivity : j⁻¹ ≠ 0),
    ← Real.div_rpow (by positivity) (by positivity),
    div_div_div_cancel_right₀ (by positivity)]

def phase (β : ℂ) (d : ℕ) :=
  (‖β‖/β.re)^((d:ℝ)/2)

theorem all_cost {E : Type} (fr : Finset E) (j : E → ℝ) (pos : ∀ i ∈ fr, 0 < j i)
    (hp : 0 < β.re) (hg : 0 < g) (d : ℕ) :
    phase (β*(g:ℂ)^2) d *
      (∏ i ∈ fr, ‖(chart (j i) β)⁻¹‖ / ‖(chart (j i) (β.re:ℂ))⁻¹‖) ≤
      Real.exp ((β.im/β.re)^2/4*((d:ℝ)+3*fr.card)) := by
  have hs := dimension hp 3
  norm_num at hs
  have h : ∀ i ∈ fr, ‖(chart (j i) β)⁻¹‖ / ‖(chart (j i) (β.re:ℂ))⁻¹‖ ≤
      Real.exp ((β.im/β.re)^2/4*3) :=
    fun i hi => (chart_ratio hp (pos i hi)).trans_le hs
  refine (mul_le_mul (effective hp hg d) (Finset.prod_le_prod (fun _ _ => by positivity) h)
    (by positivity) (Real.exp_nonneg _)).trans_eq ?_
  rw [Finset.prod_const,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.chart_ratio
#print axioms XuGap.ComponentBound.phase
#print axioms XuGap.ComponentBound.all_cost
