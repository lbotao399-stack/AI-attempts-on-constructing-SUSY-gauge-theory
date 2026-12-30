import Mathlib

/-! The constant may depend on the fixed box and the real coupling, never on cutoff or level. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators

structure Scale where
  B : ℝ
  c : ℝ
  b : ℝ
  big : 1 ≤ B
  decay : 0 < c
  growth : 1 < b

variable (q : Scale)

def Scale.loss (s : ℕ) : ℝ := Real.exp (q.B * (s + 1 : ℝ))

def Scale.weight (s : ℕ) : ℝ := Real.exp (q.B * (s + 1 : ℝ)^2)

def Scale.source (s : ℕ) : ℝ := q.B * Real.exp (-q.c * q.b^s)

theorem Scale.pos : 0 < q.B := lt_of_lt_of_le zero_lt_one q.big

theorem Scale.weight_pos (s : ℕ) : 0 < q.weight s := Real.exp_pos _

theorem Scale.loss_pos (s : ℕ) : 0 < q.loss s := Real.exp_pos _

theorem Scale.source_pos (s : ℕ) : 0 < q.source s := mul_pos q.pos (Real.exp_pos _)

theorem Scale.one (s : ℕ) : 1 ≤ q.loss s :=
  Real.one_le_exp (mul_nonneg q.pos.le (by positivity))

theorem Scale.le_weight (s : ℕ) : q.loss s ≤ q.weight s := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ q.pos.le
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem Scale.next (s : ℕ) : q.weight s * q.loss s ≤ q.weight (s + 1) := by
  unfold weight loss
  rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_one,← mul_add]
  apply mul_le_mul_of_nonneg_left _ q.pos.le
  linarith [Nat.cast_nonneg (α := ℝ) s]

theorem Scale.inc (s : ℕ) : q.weight s ≤ q.weight (s + 1) :=
  (le_mul_of_one_le_right (q.weight_pos s).le (q.one s)).trans (q.next s)

theorem Scale.square_next (s : ℕ) :
    q.weight s ^ 2 * q.loss s ≤ q.weight (s + 1) ^ 2 := by
  rw [sq,sq,mul_assoc]
  exact mul_le_mul (q.inc s) (q.next s) (mul_nonneg (q.weight_pos s).le (q.loss_pos s).le)
    (q.weight_pos _).le

#print axioms TwistedVacuum.Scale
#print axioms TwistedVacuum.Scale.loss
#print axioms TwistedVacuum.Scale.weight
#print axioms TwistedVacuum.Scale.source
#print axioms TwistedVacuum.Scale.pos
#print axioms TwistedVacuum.Scale.weight_pos
#print axioms TwistedVacuum.Scale.loss_pos
#print axioms TwistedVacuum.Scale.source_pos
#print axioms TwistedVacuum.Scale.one
#print axioms TwistedVacuum.Scale.le_weight
#print axioms TwistedVacuum.Scale.next
#print axioms TwistedVacuum.Scale.inc
#print axioms TwistedVacuum.Scale.square_next

end TwistedVacuum
end
