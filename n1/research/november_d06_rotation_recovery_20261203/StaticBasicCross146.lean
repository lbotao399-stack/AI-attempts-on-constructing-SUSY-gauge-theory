import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06StaticBasicCross146

theorem tilingScale (b l m : ℝ) (hm : l^2 ≤ m) :
    (b+l)^2 ≤ 2*(b^2+m) := by nlinarith [sq_nonneg (b-l)]

theorem rungAbsorb (x y z : ℝ) (hx : x ≤ 1/8) (hy : y ≤ 1/8)
    (hz : z ≤ 1/4) : x+y+z ≤ 1/2 := by linarith

theorem nested (E : ℕ → ℝ) (h : ∀ j, E j ≤ (1/2:ℝ)*E (j+1))
    (n k : ℕ) : E k ≤ (1/2:ℝ)^n * E (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      E k ≤ (1/2:ℝ)^n * E (k+n) := ih
      _ ≤ (1/2:ℝ)^n * ((1/2:ℝ)*E (k+n+1)) :=
        mul_le_mul_of_nonneg_left (h _) (by positivity)
      _ = (1/2:ℝ)^(n+1) * E (k+(n+1)) := by rw [pow_succ]; ring_nf

theorem crossSquare (u v e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 0 ≤ e) (h : e ≤ u+v) : e^2 ≤ 2*u^2+2*v^2 := by
  have h1 : e^2 ≤ (u+v)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u+v+e by positivity)]
  nlinarith [sq_nonneg (u-v)]

theorem shorted (h e k : ℝ) (hk : 0 ≤ k) (hc : k ≤ e*h) :
    (1-e)*h ≤ h-k ∧ h-k ≤ h := by constructor <;> nlinarith

theorem highCutoffPrice (A b l : ℝ) (hA : 0 < A) (hb : 0 < b) (hl : l ≤ A) :
    (b^2+l/b)/A ≤ b^2/A+1/b := by
  have hl' : l/b ≤ A/b := div_le_div_of_nonneg_right hl (le_of_lt hb)
  have t : (b^2+l/b)/A ≤ (b^2+A/b)/A := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hA)
    linarith
  calc
    (b^2+l/b)/A ≤ (b^2+A/b)/A := t
    _ = b^2/A+1/b := by field_simp

theorem penaltyCross (A b h v : ℝ)
    (hv : v ≤ h/A) : b^2*v ≤ b^2/A*h := by
  have t := mul_le_mul_of_nonneg_left hv (sq_nonneg b)
  calc
    b^2*v ≤ b^2*(h/A) := t
    _ = b^2/A*h := by ring

#print axioms tilingScale
#print axioms rungAbsorb
#print axioms nested
#print axioms crossSquare
#print axioms shorted
#print axioms highCutoffPrice
#print axioms penaltyCross
end D06StaticBasicCross146
