import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace D06MaskIteration154

theorem linearAccumulation (e : ℕ → ℝ) (c : ℝ)
    (h : ∀ n, e (n+1) ≤ e n + c) (n : ℕ) :
    e n ≤ e 0 + (n : ℝ)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n
    simp only [Nat.cast_succ]
    linarith

theorem telescopeStep (a b c : ℝ) (h k : ℝ)
    (first : |a-b| ≤ h) (second : |b-c| ≤ k) :
    |a-c| ≤ h+k := by
  have hsum := abs_add_le (a-b) (b-c)
  rw [show a-b+(b-c)=a-c by ring] at hsum
  linarith

theorem leftFarAfterGuards (d L k : ℝ) (h : 8*k*L ≤ d) :
    3*d/4 ≤ d-2*k*L := by linarith

theorem cappedMeans (u v t : ℝ) (h' : t≤1)
    (hmin : v≤u) :
    v ≤ (1-t)*u+t*v := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hmin)]

theorem powerReserve : (547:ℚ)/32 - 7 = 323/32 ∧
  (547:ℚ)/32 - 12 = 163/32 := by norm_num

#print axioms linearAccumulation
#print axioms telescopeStep
#print axioms leftFarAfterGuards
#print axioms cappedMeans
#print axioms powerReserve

end D06MaskIteration154
