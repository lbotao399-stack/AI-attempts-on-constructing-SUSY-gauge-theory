import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Cliff40.ExtensiveWardReference
open scoped BigOperators
set_option autoImplicit false

/-- More than the number of local source tags necessarily repeats a tag.
    In the exterior algebra this annihilates every selected product. -/
theorem local_occupancy_repeat (n : ℕ) (f : Fin (n+1) → Fin n) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! h
  have hi : Function.Injective f := by
    intro i j hij
    by_contra he
    exact h i j he hij
  have hc := Fintype.card_le_of_injective f hi
  simpa using hc

/-- Noncommutative block splitting: the exact local diagonal inverse is
    kept, and only the offsite factor is eligible for a geometric test. -/
theorem block_factor {R : Type*} [Ring R] (D E BInv : R)
    (h : (1+D)*BInv=1) :
    1+(D+E) = (1+D)*(1+BInv*E) := by
  rw [mul_add, mul_one, ← mul_assoc, h, one_mul]
  exact (add_assoc 1 D E).symm

/-- Exact full inverse in its correct noncommuting order. -/
theorem block_right_inverse {R : Type*} [Ring R] (B K BInv KInv : R)
    (hB : B*BInv=1) (hK : (1+K)*KInv=1) :
    (B*(1+K))*(KInv*BInv)=1 := by
  rw [mul_assoc B (1+K), ← mul_assoc (1+K) KInv BInv, hK, one_mul, hB]

theorem block_left_inverse {R : Type*} [Ring R] (B K BInv KInv : R)
    (hB : BInv*B=1) (hK : KInv*(1+K)=1) :
    (KInv*BInv)*(B*(1+K))=1 := by
  rw [mul_assoc KInv BInv, ← mul_assoc BInv B (1+K), hB, one_mul, hK]

/-- Local source occupation makes the geometric inverse exact at finite order.
    No numerical smallness on this diagonal block is assumed. -/
theorem finite_geometric_right {R : Type*} [Ring R] (D : R) (n : ℕ)
    (h : (-D)^(n+1)=0) : (1+D)*(∑ k ∈ Finset.range (n+1), (-D)^k)=1 := by
  have H : ∀ m : ℕ, (1+D)*(∑ k ∈ Finset.range m, (-D)^k)=1-(-D)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul]
      have hh : D*(-D)^m = -((-D)^(m+1)) := by
        rw [pow_succ', neg_mul, neg_neg]
      rw [hh]
      abel
  rw [H,h,sub_zero]

/-- An O(B⁴) additional packet/alarm log fee can be split off from an
    already available superpolynomial alarm exponent. -/
theorem absorb_alarm (a f cost : ℝ) (h : 2*cost≤a*f) :
    -a*f+cost ≤ -(a*f)/2 := by linarith

/-- But the algebraic rectangular envelope alone cannot imply a reduction
    of its cost below a fixed inverse power budget: the needed comparison
    is separate, not a consequence of positivity. -/
theorem envelope_log_comparison (c B r logβ : ℝ)
    (h : r*logβ < c*B^4) : 1 < Real.exp (c*B^4-r*logβ) := by
  exact Real.one_lt_exp_iff.mpr (sub_pos.mpr h)

#print axioms local_occupancy_repeat
#print axioms block_factor
#print axioms block_right_inverse
#print axioms block_left_inverse
#print axioms finite_geometric_right
#print axioms absorb_alarm
#print axioms envelope_log_comparison
end Cliff40.ExtensiveWardReference
