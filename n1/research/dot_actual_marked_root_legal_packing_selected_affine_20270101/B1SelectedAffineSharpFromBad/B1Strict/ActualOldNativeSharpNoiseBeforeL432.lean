import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
namespace Step17Source.Occupied.Marked
/-- The exact crossing-count coefficient and sharp parent-ball radius for the
literal original P=(J+3)L schedule have no L dependence. -/
theorem actualOldNativeSharpNoiseBeforeL432 (J L : ℕ) (hL : 0 < L) :
    (L+8*((J+3)*L))/L = 1+8*(J+3) ∧
    2*((L+8*((J+3)*L))/L)+3 = 2*(1+8*(J+3))+3 ∧
    (1+50*(((L+8*((J+3)*L))/L+4:ℕ):ℝ)) *
      (6*(2*((2*((L+8*((J+3)*L))/L)+3:ℕ):ℝ)+2)) =
    (1+50*((1+8*(J+3)+4:ℕ):ℝ)) *
      (6*(2*((2*(1+8*(J+3))+3:ℕ):ℝ)+2)) := by
  have h : (L+8*((J+3)*L))/L = 1+8*(J+3) := by
    rw [show L+8*((J+3)*L)=(1+8*(J+3))*L by ring, Nat.mul_div_cancel _ hL]
  simp only [h, and_self]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharpNoiseBeforeL432
