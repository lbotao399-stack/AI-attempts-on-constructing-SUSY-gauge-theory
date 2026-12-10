import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06R123Twist

-- The common reference measure, not a lower bound on the pointwise closure.
theorem reweighted_reciprocal {ι : Type*} [Fintype ι] (nu d : ι → ℝ)
    (hn : ∑ i, nu i = 1) (hd : ∀ i, d i ≠ 0) (z : ℝ) (hz : z ≠ 0) :
    (∑ i, (nu i * d i / z) / d i) = 1/z := by
  have he (i : ι) : (nu i * d i / z) / d i = nu i / z := by
    field_simp [hz, hd i]
  calc
    _ = ∑ i, nu i / z := Finset.sum_congr rfl (fun i _ => he i)
    _ = 1/z := by rw [show (∑ i, nu i / z) = (∑ i, nu i)*z⁻¹ by
                              simp only [div_eq_mul_inv, Finset.sum_mul], hn]; ring

theorem reweighted_mark {ι : Type*} [Fintype ι] (nu d f : ι → ℝ)
    (hd : ∀ i, d i ≠ 0) (z : ℝ) (hz : z ≠ 0) :
    (∑ i, (nu i * d i / z) * f i / d i) = (∑ i, nu i * f i)/z := by
  have he (i : ι) : (nu i * d i / z) * f i / d i = nu i * f i / z := by
    field_simp [hz, hd i]
  calc
    _ = ∑ i, nu i * f i / z := Finset.sum_congr rfl (fun i _ => he i)
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

theorem sector_sum_bound (p : Fin 8 → ℝ) (z : ℝ) (h : ∀ i, p i ≤ z) :
    ∑ i, p i ≤ 8*z := by
  calc
    ∑ i, p i ≤ ∑ _i : Fin 8, z := Finset.sum_le_sum (fun i _ => h i)
    _ = 8*z := by simp

theorem reciprocal_bound (total z eps s : ℝ)
    (hz : 0 < z) (he : 0 ≤ eps) (hs : 0 ≤ s) (hsmall : eps ≤ 1/2)
    (hsmall' : s ≤ 1/2)
    (ht : total ≤ 8*(1+s)*z) :
    total/(8*(1-eps)*(1-s)*z) ≤ 1+8*(eps+s) := by
  have hden : 0 < 8*(1-eps)*(1-s)*z :=
    mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (by linarith)) (by linarith)) hz
  rw [div_le_iff₀ hden]
  have hp : 0 ≤ eps*s := mul_nonneg he hs
  have hprod : 1/4 ≤ (1-eps)*(1-s) := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-eps by linarith)
                         (show 0 ≤ 1/2-s by linarith)]
  have h1 : 0 ≤ (eps+s)*(4*(1-eps)*(1-s)-1) := by
    exact mul_nonneg (by linarith) (by linarith)
  have h2 : 1+s ≤ (1+8*(eps+s))*((1-eps)*(1-s)) := by
    nlinarith [h1]
  calc
    total ≤ 8*(1+s)*z := ht
    _ ≤ 8*((1+8*(eps+s))*((1-eps)*(1-s)))*z := by
      gcongr
    _ = (1+8*(eps+s))*(8*(1-eps)*(1-s)*z) := by ring

theorem flux_difference (a b c d ep : ℝ)
    (ha : -ep ≤ a) (hb : -ep ≤ b) (hc : -ep ≤ c) (hd : -ep ≤ d) :
    -ep ≤ (a+b+c+d)/4 := by linarith

theorem two_half_bound (a b ql qr : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hql : 0 ≤ ql) (hqr : 0 ≤ qr)
    (h₁ : a^2 ≤ ql^2) (h₂ : b^2 ≤ qr^2) :
    a*b ≤ ql*qr := by
  have hla : a ≤ ql := by nlinarith [_ha, hql]
  have hlb : b ≤ qr := by nlinarith [hb, hqr]
  exact mul_le_mul hla hlb hb hql

theorem mark_or_identity (l p a : ℝ) (h : |p| ≤ l) (ha : 0 ≤ a) :
    a*p ≤ a*l := mul_le_mul_of_nonneg_left ((le_abs_self p).trans h) ha

#print axioms reweighted_reciprocal
#print axioms reweighted_mark
#print axioms sector_sum_bound
#print axioms reciprocal_bound
#print axioms flux_difference
#print axioms two_half_bound
#print axioms mark_or_identity
end D06R123Twist
