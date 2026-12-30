import Endpoint.Cost
import Endpoint.All

/-! A separate reordering, choice of free coordinate and comparison error for each anchored marginal. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {ι : Type} [DecidableEq ι]
variable {β E : Type} [Fintype ι] [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : (ι → β) → E) (f : (ι → Option β) → ℂ)
variable {m d R n o W : ℝ} {t : β}

structure Face (Y : (ι → β) → E) (f : (ι → Option β) → ℂ) (t : β)
    (s : Finset ι) (m d R n o W : ℝ) where
  α : Type
  F : Type
  add : NormedAddCommGroup F
  κ : Type
  fin : Fintype κ
  labels : List α
  positions : (Fin labels.length → β) ≃ (s → β)
  vector : List (α × β) → F
  weights : κ → α → β → ℝ
  cap : ℝ
  cost : ℝ
  error : (s → β) → ℝ
  pos : 0 ≤ cap
  budget : cap * ((Fintype.card κ : ℝ)*cost) ≤ W
  paid : ∀ i, covers (weights i) vector labels m d R n o cost
  major : ∀ z,
    ‖anchored f s (complete s t (positions z))‖ * ‖partialWord Y s (positions z)‖ ≤
      cap * (∑ i, weight (weights i) labels z) * ‖vector (word labels z)‖ + error (positions z)

variable {s : Finset ι} (H : Face Y f t s m d R n o W)

def Face.loss := ∑ z, H.error z

omit [NormedSpace ℂ E] in
theorem Face.cap_sum (hn : 0 ≤ n) :
    price Y f t s ≤ W * (n + allowance m d R n o) + H.loss Y f := by
  letI := H.fin
  letI := H.add
  rw [price,← Equiv.sum_comp H.positions]
  refine (sum_le_sum fun i _ => H.major i).trans ?_
  rw [sum_add_distrib, Equiv.sum_comp H.positions]
  refine add_le_add ?_ le_rfl
  simp only [mul_assoc,← mul_sum]
  have e := cover_sum H.weights H.paid
  simp only [value,run_eq] at e
  simp only [sum_mul]
  rw [sum_comm]
  exact (mul_le_mul_of_nonneg_left e H.pos).trans
    (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right H.budget (add_nonneg hn (Real.sqrt_nonneg _)))

#print axioms Endpoint.Face
#print axioms Endpoint.Face.loss
#print axioms Endpoint.Face.cap_sum

end Endpoint
end
