import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Iterating a one-angle trace inequality. R consists of the remaining
    suprema, S lists the angular derivatives that have already been taken. -/
theorem trace_box (B : Finset ι → Finset ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (step : ∀ (S R : Finset ι) (i : ι), i ∉ S → i ∉ R → Disjoint S R →
      B S (insert i R) ≤ B S R + c * B (insert i S) R)
    (S R : Finset ι) (h : Disjoint S R) :
    B S R ≤ ∑ D ∈ R.powerset, c^D.card * B (S ∪ D) ∅ := by
  induction R using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i R hi ih =>
      have hs : i ∉ S := fun hh => disjoint_left.mp h hh (mem_insert_self _ _)
      have hr : Disjoint S R := h.mono_right (subset_insert _ _)
      have h' : Disjoint (insert i S) R := disjoint_insert_left.mpr ⟨hi,hr⟩
      rw [sum_powerset_insert hi]
      refine (step _ _ i hs hi hr).trans (add_le_add (ih _ hr) ?_)
      refine (mul_le_mul_of_nonneg_left (ih _ h') hc).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun D hd => ?_
      have hd' : i ∉ D := fun hh => hi (mem_powerset.mp hd hh)
      rw [card_insert_of_not_mem hd', pow_succ', ← mul_assoc, insert_union, union_insert]

theorem two_disjoint (R S D : Finset ι) (h : Disjoint S R) (hd : D ∈ R.powerset) :
    (S ∪ D).card = S.card + D.card :=
  card_union_of_disjoint (h.mono_right (mem_powerset.mp hd))

omit [DecidableEq ι] in
theorem cost (R : Finset ι) (c : ℝ) :
    ∑ D ∈ R.powerset, c^D.card = (1+c)^R.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => c) R).symm

omit [DecidableEq ι] in
theorem partitions (S : Finset ι) (c : ℝ) :
    ∑ D ∈ S.powerset, (1+c)^D.card = (2+c)^S.card := by
  rw [cost, ← add_assoc, one_add_one_eq_two]

variable [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Individual choices may have zero likelihood. Only the sum is bounded below. -/
theorem restore_tags (p w : ∀ i, α i → ℝ) (a b : ι → ℝ) (H : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hh : 0 ≤ H)
    (hl : ∀ i, a i ≤ ∑ t, p i t * w i t) :
    (∏ i, a i) * ((∏ i, b i) * H) ≤
      (∏ i, b i) * (∑ t : ∀ i, α i, (∏ i, p i (t i) * w i (t i)) * H) := by
  rw [← sum_mul, ← Fintype.prod_sum (fun i t => p i t * w i t), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hb i)
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => ha i) (fun i _ => hl i)) hh

#print axioms Overlap.GraphCondition.trace_box
#print axioms Overlap.GraphCondition.two_disjoint
#print axioms Overlap.GraphCondition.cost
#print axioms Overlap.GraphCondition.partitions
#print axioms Overlap.GraphCondition.restore_tags

end Overlap.GraphCondition
