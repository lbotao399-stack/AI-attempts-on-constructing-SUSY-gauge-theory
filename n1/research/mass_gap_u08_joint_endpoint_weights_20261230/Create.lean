import Endpoint.Pairs

/-! First-row expansion with one creation operator and all scalar contractions. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}

def cost (w p : α → σ → ℝ) (a : α) := ∑ i, w a i * p a i

def charged (w p : α → σ → ℝ) (b : α × σ → α × σ → ℂ) (B : ℝ) (a : α) :=
  cost w p a ≤ B ∧ ∀ x, line b w a x ≤ B

theorem split_head (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖) (l : List α) :
    value w Y (a::l) ≤ cost w p a * value w Y l + crossing b w Y a l := by
  rw [value_cons,cost,sum_mul,crossing,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw a i)
  rw [value,value,← run_scalar,← run_add]
  refine run_mono hw _ fun r => ?_
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hc _ _ _) le_rfl)

theorem recurse (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (ha : charged w p b B a) (l : List α) :
    value w Y (a::l) ≤ B * (value w Y l + removeSum l (value w Y)) := by
  rw [mul_add]
  exact (split_head hw h hc _).trans
    (add_le_add (mul_le_mul_of_nonneg_right ha.1 (value_pos hw _ _))
      (cross_bound hw ha.2 _))

theorem first (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (ha : charged w p b B a) :
    value w Y [a] ≤ B * ‖Y []‖ := by
  have t := recurse hw h hc ha []
  simpa only [removeSum,add_zero,value,run] using t

#print axioms Endpoint.cost
#print axioms Endpoint.charged
#print axioms Endpoint.split_head
#print axioms Endpoint.recurse
#print axioms Endpoint.first

end Endpoint
end
