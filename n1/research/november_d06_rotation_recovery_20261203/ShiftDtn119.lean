import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite constants/relative scalar and derivative budget helpers for R119.
  Does not formalize the physical transfer, nuclear norms or elliptic kernel. -/
namespace D06R119ShiftDtn
open scoped BigOperators

theorem inverse_scalar (f g h s : ℝ) (H: 2*f-g-h ≤ s) :
    f-g ≤ h-f+s := by linarith

theorem chord_taylor_margin :
    (101/100:ℝ) - (101/100)^3*(43/100)^2/24 ≥ 1 := by norm_num

theorem short_chord_slope (s : ℝ) (h₀ : 0≤s) (h : s≤43/100) :
    2*(101/100:ℝ)^2*(1+1/50)*s^2≤(91/100)*s := by
  have hs : s^2≤(43/100:ℝ)*s := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h)]
  calc
    _ ≤ (2*(101/100:ℝ)^2*(1+1/50)*(43/100))*s := by nlinarith
    _ ≤ _ := by nlinarith [h₀]

theorem four_face (a b c d : ℝ) :
    (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem sum_cost {ι : Type*} (s : Finset ι) (a : ι→ℝ) (S : ℝ)
    (hn : ∀ i∈s, 0≤a i) (ha : ∀ i∈s, a i≤S) :
    (∑ i∈s, (a i)^2) ≤ S*(∑ i∈s, a i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by nlinarith [mul_nonneg (hn i hi) (sub_nonneg.mpr (ha i hi))])

theorem young_radius (a b δ : ℝ) (hδ : 0<δ) :
    (a+b)^2 ≤ (1+δ)*a^2+(1+1/δ)*b^2 := by
  have hh : 2*a*b-δ*a^2≤b^2/δ := by
    apply (le_div_iff₀ hδ).2
    nlinarith [sq_nonneg (δ*a-b)]
  have he : (1+1/δ)*b^2=b^2+b^2/δ := by ring
  rw [he]
  nlinarith

theorem near_kernel_margin : (99/100:ℝ) - 91/100 = 8/100 := by norm_num

theorem far_kernel_margin : (99/100:ℝ) - 95/100 = 4/100 := by norm_num

theorem physical_tail_sq : (2*(95/100)*(43/100)*4:ℝ)>3 := by norm_num

theorem radius_split (r h h₁ h₂ : ℝ) (hn : h≠0) (hs : h₁+h₂=h) :
    r*h₁/h+r*h₂/h=r := by rw [← add_div,←mul_add,hs]; field_simp

theorem scaled_pair_order (β h r : ℝ) (hβ : β≠0) (hr : r=β*h) :
    r/β^2=h/β := by rw [hr]; field_simp

#print axioms inverse_scalar
#print axioms chord_taylor_margin
#print axioms short_chord_slope
#print axioms four_face
#print axioms sum_cost
#print axioms young_radius
#print axioms near_kernel_margin
#print axioms far_kernel_margin
#print axioms physical_tail_sq
#print axioms radius_split
#print axioms scaled_pair_order
end D06R119ShiftDtn

