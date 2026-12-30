import XuGap.WardTaperExchange

/-!
# Optimized exponential transfer with no constant factor
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {p q c r : ℝ}

theorem tilted_mix (x : ℝ) (hr : 0 ≤ r) :
    r+1 ≤ r * Real.exp (-x) + Real.exp (r*x) := by
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) hr, Real.add_one_le_exp (r*x)]

theorem rarity_scalar (l : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) (he : p ≤ Real.exp c * q) :
    (r+1)*p ≤ r*Real.exp l * q + Real.exp (-(r*l)) * (Real.exp (r*c) * p) := by
  refine (mul_le_mul_of_nonneg_right (tilted_mix (c-l) hr) hp).trans ?_
  rw [add_mul,neg_sub,sub_eq_add_neg,Real.exp_add,mul_sub,sub_eq_add_neg,Real.exp_add]
  refine add_le_add ?_ (le_of_eq (by ring))
  rw [← mul_assoc, mul_assoc (r*Real.exp l)]
  exact mul_le_mul_of_nonneg_left (exp_lower he) (mul_nonneg hr (Real.exp_pos _).le)

theorem optimize_rarity {z u v B D : ℝ} (hr : 0 ≤ r)
    (hu : u ≤ Real.exp (-D) * z) (hv : v ≤ Real.exp B * z)
    (hc : ∀ l : ℝ, (r+1)*p ≤ r*Real.exp l * u + Real.exp (-(r*l)) * v) :
    p ≤ Real.exp ((B-r*D)/(r+1)) * z := by
  let l := (B+D)/(r+1)
  have hr' : 0 < r+1 := by linarith
  have h1 : l+-D = (B-r*D)/(r+1) := by
    unfold l
    field_simp
    ring
  have h2 : -(r*l)+B = (B-r*D)/(r+1) := by
    unfold l
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hr'
  refine (hc l).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hr (Real.exp_pos _).le))
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)).trans ?_)
  rw [mul_assoc r, ← mul_assoc (Real.exp l), ← Real.exp_add, h1,
      ← mul_assoc (Real.exp (-(r*l))), ← Real.exp_add, h2]
  exact le_of_eq (by ring)

#print axioms XuGap.WardTaper.tilted_mix
#print axioms XuGap.WardTaper.rarity_scalar
#print axioms XuGap.WardTaper.optimize_rarity

end XuGap.WardTaper
