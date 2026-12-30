import Endpoint.Lists
import Endpoint.Tuple
import ExteriorRead.Cells

/-! A joint multiplier can inspect the whole height assignment and the draw. Grouping is arbitrary. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F G τ : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ G] [Fintype τ] [DecidableEq τ] (l : List α)
  (Y : List (α × σ) → F) (g : (Fin l.length → σ) → τ)
  (m : (Fin l.length → σ) → ℂ)
  (P : (Fin l.length → σ) → F → G)

def cells := ∑ j, ‖ExteriorRead.group g (fun z => m z • P z (Y (word l z))) j‖

omit [NormedAddCommGroup F] in
theorem cells_nonneg : 0 ≤ cells l Y g m P :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem group_bound {K : ℝ}
    (hm : ∀ z, ‖m z‖ ≤ K * weight w l z)
    (hp : ∀ z v, ‖P z v‖ ≤ ‖v‖) :
    cells l Y g m P ≤ K * value w Y l := by
  rw [value,run_eq,mul_sum]
  refine (ExteriorRead.group_price g _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))

theorem sum_bound {κ : Type} [Fintype κ] (w : κ → α → σ → ℝ) {K : ℝ}
    (hm : ∀ z, ‖m z‖ ≤ K * ∑ i, weight (w i) l z)
    (hp : ∀ z v, ‖P z v‖ ≤ ‖v‖) :
    cells l Y g m P ≤ K * ∑ i, value (w i) Y l := by
  simp only [value,run_eq]
  rw [sum_comm,mul_sum]
  refine (ExteriorRead.group_price g _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,← sum_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))

variable [NormedSpace ℂ F] {p : α → σ → ℝ}
  {b : α × σ → α × σ → ℂ} {C : α × σ → F → F}
  {A t X K : ℝ} {d : ℕ}

theorem joint (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (h₀ : ‖Y []‖ ≤ X) (hd : d ≤ 1)
    (hl : eligible (charged w p b (A*t)) l)
    (h₁ : ∀ x ∈ l, value w Y [x] ≤ A*t^d*X)
    (hk : 0 ≤ K) (hm : ∀ z, ‖m z‖ ≤ K * weight w l z)
    (hp : ∀ z v, ‖P z v‖ ≤ ‖v‖) :
    cells l Y g m P ≤ K * bound A t X d l.length :=
  (group_bound l Y g m P hm hp).trans (mul_le_mul_of_nonneg_left
    (propagation ha ht hs hw h hc h₀ l hd hl h₁) hk)

#print axioms Endpoint.cells
#print axioms Endpoint.cells_nonneg
#print axioms Endpoint.group_bound
#print axioms Endpoint.sum_bound
#print axioms Endpoint.joint

end Endpoint
end
