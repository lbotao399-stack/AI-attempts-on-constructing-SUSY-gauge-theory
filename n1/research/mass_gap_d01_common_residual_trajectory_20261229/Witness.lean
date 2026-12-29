import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! Dropping one largest bound in each nontrivial cycle.
    Bounds are squared to avoid rounding the half power. -/

theorem cycle_cut {p q z : ℝ} (hq : 0 ≤ q) (hs : q ≤ p)
    (hz : 0 ≤ z) (hu : z ≤ 1) : (q*z)^2 ≤ p*q*z := by
  have a : q*z ≤ p := (mul_le_of_le_one_right hq hu).trans hs
  rw [sq, mul_assoc p]
  exact mul_le_mul_of_nonneg_right a (mul_nonneg hq hz)

theorem keep_edge {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) : p^2 ≤ p := by nlinarith

theorem join_components {a b x y : ℝ} (h : a^2 ≤ x) (g : b^2 ≤ y) :
    (a*b)^2 ≤ x*y := by
  rw [mul_pow]
  exact mul_le_mul h g (sq_nonneg _) ((sq_nonneg _).trans h)

theorem join_list {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (h : ∀ i, (a i)^2 ≤ b i) :
    (∏ i ∈ s, a i)^2 ≤ ∏ i ∈ s, b i := by
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => h i)

theorem endpoint_close {h R p : ℝ} (hh : 0 < h) (hp : p ≤ (R/h)^4) :
    (h^2)^2 * p ≤ R^4 := by
  calc
    _ ≤ (h^2)^2 * (R/h)^4 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem endpoint_far {h H p a d : ℝ} (hh : 0 < h) (hH : 0 ≤ H)
    (hp : p ≤ (H/h)^3) (ha : 0 ≤ a) (cap : a*h ≤ d) :
    a*(h^2)^2*p ≤ d*H^3 := by
  calc
    _ ≤ a*(h^2)^2*(H/h)^3 :=
       mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sq_nonneg _))
    _ = a*h*H^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (pow_nonneg hH _)

theorem short_exponents :
    (1:ℚ)/2-2/8=1/4 ∧ 1/10-3/(2*(20:ℚ))=1/40 ∧
    (1:ℚ)/2-2+5/2-4/20=4/5 ∧
    (10:ℚ)/1000000 < 1/40-1/100 := by norm_num

theorem large_degree_reserve :
    (1:ℚ)/2+2/5=9/10 ∧ (1:ℚ)/100000000 < (2/5)/1000000 := by norm_num

#print axioms Overlap.CommonSea.cycle_cut
#print axioms Overlap.CommonSea.keep_edge
#print axioms Overlap.CommonSea.join_components
#print axioms Overlap.CommonSea.join_list
#print axioms Overlap.CommonSea.endpoint_close
#print axioms Overlap.CommonSea.endpoint_far
#print axioms Overlap.CommonSea.short_exponents
#print axioms Overlap.CommonSea.large_degree_reserve

end Overlap.CommonSea
