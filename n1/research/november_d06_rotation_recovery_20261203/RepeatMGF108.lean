import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite inequalities for actual arithmetic-average path moment transport.
The original gauge law and Haar analytic MGF are the pinned written proofs. -/
namespace D06.RepeatMGF108

theorem fiveChord (a b c d e : ℝ) :
  (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]

theorem meanLoss (q s t : ℝ) (ht : s ≤ t) :
    1-q ≤ (t-q)+(1-s) := by linarith

theorem exactRowColumn :
  (3*0^2+9*3^2+18*6^2+21*9^2+18*12^2+9*15^2+3*18^2:ℕ)=81*99 ∧
  (45*9/81:ℝ)=5 ∧ (5+5*6*14:ℕ)=425 ∧ (405+5*4*99:ℕ)=2385 := by norm_num

theorem weightAbsorb (u lam B : ℝ) (hB : 0 < B) (_hu : 0 ≤ u)
    (hs : u ≤ lam/425) (hb : u ≤ B/60) :
    425*u ≤ lam ∧ 30*u/B ≤ 1/2 := by
  constructor
  · linarith
  · apply (div_le_iff₀ hB).mpr
    linarith

theorem noiseBudget (u B : ℝ) (hB : 0 < B) :
    3*(5/B)*(4*u) = 60*u/B := by field_simp; ring

theorem recurrenceStep (h h0 d R u : ℝ) (hu : 0 ≤ u) (hh : h ≤ h0) (hR : 0 ≤ R) :
    (R*h+d)*u ≤ (R*h0+d)*u := by
   have hle : R*h+d ≤ R*h0+d := by linarith [mul_le_mul_of_nonneg_left hh hR]
   exact mul_le_mul_of_nonneg_right hle hu

#print axioms fiveChord
#print axioms meanLoss
#print axioms exactRowColumn
#print axioms weightAbsorb
#print axioms noiseBudget
#print axioms recurrenceStep
end D06.RepeatMGF108
