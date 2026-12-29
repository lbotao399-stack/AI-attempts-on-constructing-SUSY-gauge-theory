import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A test of the stronger statement with two unrestricted endpoints
and no spectator projection. The law here is a finite example only. -/

namespace ExteriorRead

noncomputable def dFirst (w : ℝ) := w^2 / (1+w^6)
noncomputable def dSecond (w : ℝ) := w^2 / (4+w^6)
noncomputable def zFirst (w : ℝ) := 1 / (w*(1+w^6))
noncomputable def zSecond (w : ℝ) := 2 / (w*(4+w^6))

/-- Pfaffian of the off-diagonal six-slot cell in example.md. -/
noncomputable def six (a b x y : ℝ) :=
  (a+b)*(a*y+x*b) + (x+y)*(x*y-a*b)

theorem six_expansion (a b x y : ℝ) :
    six a b x y = y*(a^2+x^2) + x*(b^2+y^2) := by
  unfold six
  ring

theorem six_lower {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*x^2 ≤ six a b x y := by
  rw [six_expansion]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg a)) hy).trans
    (le_add_of_nonneg_right (mul_nonneg hx (add_nonneg (sq_nonneg b) (sq_nonneg y))))

theorem six_exact {w : ℝ} (hw : 0 < w) :
    six (dFirst w) (dSecond w) (zFirst w) (zSecond w) =
      3 / (w^3 * (1+w^6) * (4+w^6)) := by
  rw [six_expansion]
  unfold dFirst dSecond zFirst zSecond
  have h₁ : 0 < 1+w^6 := by positivity
  have h₂ : 0 < 4+w^6 := by positivity
  field_simp
  ring

theorem six_diverges {w : ℝ} (hw : 0 < w) (hh : w ≤ 1) :
    3/(10*w) ≤ w^2 * six (dFirst w) (dSecond w) (zFirst w) (zSecond w) := by
  rw [six_exact hw]
  have h : w^6 ≤ 1 := pow_le_one₀ hw.le hh
  have h₁ : 0 < 1+w^6 := by positivity
  have h₂ : 0 < 4+w^6 := by positivity
  have hv : (1+w^6)*(4+w^6) ≤ 10 := by
    have he := mul_le_mul (show 1+w^6 ≤ 2 by linarith)
      (show 4+w^6 ≤ 5 by linarith) h₂.le (by norm_num)
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ w^3 by positivity)]

theorem odd_example {w : ℝ} (hw : 0 < w) :
    w^2 * (2*(dFirst w+dSecond w)) ≤ 4*w^4 := by
  have h₁ : dFirst w ≤ w^2 :=
    div_le_self (sq_nonneg w) (le_add_of_nonneg_right (by positivity))
  have h₂ : dSecond w ≤ w^2 :=
    div_le_self (sq_nonneg w) (by nlinarith [show 0 ≤ w^6 by positivity])
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg w)]

end ExteriorRead

#print axioms ExteriorRead.dFirst
#print axioms ExteriorRead.dSecond
#print axioms ExteriorRead.zFirst
#print axioms ExteriorRead.zSecond
#print axioms ExteriorRead.six
#print axioms ExteriorRead.six_expansion
#print axioms ExteriorRead.six_lower
#print axioms ExteriorRead.six_exact
#print axioms ExteriorRead.six_diverges
#print axioms ExteriorRead.odd_example
