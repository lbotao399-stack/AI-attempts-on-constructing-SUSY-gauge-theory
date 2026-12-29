import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! A deterministic product bound retaining one changed factor.
All estimates apply to complex phases. -/

variable {ι : Type*} [DecidableEq ι]

def ticket (x y : ι → ℂ) (i j : ι) : ℝ :=
  if j = i then ‖x j - y j‖ else ‖x j‖ + ‖y j‖

theorem ticket_nonneg (x y : ι → ℂ) (i j : ι) :
    0 ≤ ticket x y i j := by
  unfold ticket
  split <;> positivity

theorem split_tickets (s : Finset ι) {a : ι} (ha : a ∉ s) (x y : ι → ℂ) :
    (∑ i ∈ insert a s, ∏ j ∈ insert a s, ticket x y i j)
    = ‖x a - y a‖ * (∏ j ∈ s, (‖x j‖ + ‖y j‖))
       + (‖x a‖ + ‖y a‖) * (∑ i ∈ s, ∏ j ∈ s, ticket x y i j) := by
  rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.mul_sum]
  congr 1
  · rw [show ticket x y a a = ‖x a - y a‖ by simp [ticket]]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [ticket, ne_of_mem_of_not_mem hj ha]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.prod_insert ha]
    have hn : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
    simp [ticket, hn]

lemma two_costs {x y u v : ℂ} {U D : ℝ}
    (hu : ‖u‖ ≤ U) (hd : ‖u - v‖ ≤ D) :
    ‖x * u - y * v‖ ≤ ‖x - y‖ * U + (‖x‖ + ‖y‖) * D := by
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    (mul_le_mul (le_add_of_nonneg_left (norm_nonneg x)) hd (norm_nonneg _) (by positivity))

theorem product_error (s : Finset ι) (x y : ι → ℂ) :
    ‖(∏ j ∈ s, x j) - (∏ j ∈ s, y j)‖
          ≤ ∑ i ∈ s, ∏ j ∈ s, ticket x y i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [split_tickets s ha, Finset.prod_insert ha, Finset.prod_insert ha]
    apply two_costs _ ih
    rw [norm_prod]
    exact Finset.prod_le_prod (fun j _ ↦ norm_nonneg _) fun j _ ↦
      le_add_of_nonneg_right (norm_nonneg _)

#print axioms Overlap.SeaMass.ticket
#print axioms Overlap.SeaMass.ticket_nonneg
#print axioms Overlap.SeaMass.split_tickets
#print axioms Overlap.SeaMass.two_costs
#print axioms Overlap.SeaMass.product_error

end Overlap.SeaMass
