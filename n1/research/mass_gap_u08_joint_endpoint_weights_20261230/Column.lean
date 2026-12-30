import Endpoint.Create
import ExteriorRead.Direct

/-! Two prices at a weighted endpoint. Only one label is used in a direct contraction, even at a tie. -/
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
open Matrix ExteriorRead
variable {ι η : Type} [Fintype ι] [Fintype η]
  {R u : ℝ} {c : σ → ℝ} {p : α → σ → ℝ}

theorem scalar_price (P : α → Frame σ ι R) (hr : 0 ≤ R) (hu : 0 ≤ u)
    (hw : ∀ x i, 0 ≤ w x i) (hv : ∀ x i, w x i ≤ 1)
    (d : ∀ x i j, i ≠ j → b (a,i) (x,j) = 0)
    (q : ∀ x i, c i * ‖b (a,i) (x,i)‖ ≤ (P a).r i * (P x).r i)
    (r : ∀ i, w a i ≤ u * c i) (x : α) :
    line b w a x ≤ u*R^2 := by
  classical
  have t := mul_le_mul_of_nonneg_left (lengths (P a) (P x) hr hr) hu
  rw [line,pow_two]
  refine le_trans ?_ t
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single i]
  · calc
      _ ≤ w a i * ‖b (a,i) (x,i)‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (hv x i)) (hw _ _)
      _ ≤ u * c i * ‖b (a,i) (x,i)‖ := mul_le_mul_of_nonneg_right (r i) (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q x i) hu
  · intro j _ h
    rw [d x i j (Ne.symm h),norm_zero,mul_zero]
  simp

theorem column_price (P : Frame σ ι R) (X : Matrix η ι ℂ)
    (h : ∀ i, w a i * p a i ≤ ‖col X P i‖) (hc : 0 ≤ B) (he : R^2 * energy X ≤ B^2) :
    cost w p a ≤ B := by
  refine (sum_le_sum fun i _ => h i).trans ?_
  exact le_of_sq_le_sq ((column_sum X P).trans he) hc

theorem input_prices (P : α → Frame σ ι R) (X : Matrix η ι ℂ)
    (hr : 0 ≤ R) (hu : 0 ≤ u) (hc : 0 ≤ B)
    (hw : ∀ x i, 0 ≤ w x i) (hv : ∀ x i, w x i ≤ 1)
    (d : ∀ x i j, i ≠ j → b (a,i) (x,j) = 0)
    (q : ∀ x i, c i * ‖b (a,i) (x,i)‖ ≤ (P a).r i * (P x).r i)
    (r : ∀ i, w a i ≤ u * c i) (z : u*R^2 ≤ B)
    (h : ∀ i, w a i * p a i ≤ ‖col X (P a) i‖)
    (he : R^2 * energy X ≤ B^2) :
    charged w p b B a :=
  ⟨column_price (P a) X h hc he,
    fun x => (scalar_price P hr hu hw hv d q r x).trans z⟩

#print axioms Endpoint.scalar_price
#print axioms Endpoint.column_price
#print axioms Endpoint.input_prices

end Endpoint
end
