import Mathlib

/-! The real normal-square integral and determinant allowance at fixed rank. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Real
variable {ι : Type*} [Fintype ι]


def normalTilt (d x : ℝ) := exp (d*x^2/2) * (exp (-(1/2)*x^2) / √(2*π))

def normalProduct (d z : ι → ℝ) := ∏ i, normalTilt (d i) (z i)

theorem normal_eq (d x : ℝ) :
    normalTilt d x = exp (-((1-d)/2)*x^2) / √(2*π) := by
  rw [normalTilt, ← mul_div_assoc, ← exp_add]
  congr 2
  ring

theorem normal_integral (d : ℝ) (hd : d < 1) :
    (∫ x : ℝ, normalTilt d x) = √(1/(1-d)) := by
  have hp : 0 < 1-d := sub_pos.mpr hd
  simp_rw [normal_eq]
  rw [integral_div, integral_gaussian, ← Real.sqrt_div (by positivity)]
  congr 1
  have h : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem product_integral (d : ι → ℝ) (hd : ∀ i, d i < 1) :
    (∫ z : ι → ℝ, normalProduct d z) = ∏ i, √(1/(1-d i)) := by
  rw [show normalProduct d = (fun z => ∏ i, normalTilt (d i) (z i)) from rfl,
    integral_fintype_prod_eq_prod ι (fun i => normalTilt (d i))]
  exact Finset.prod_congr rfl (fun i _ => normal_integral _ (hd i))

theorem product_finite (d : ι → ℝ) (hd : ∀ i, d i < 1) :
    Integrable (normalProduct d) := by
  by_contra hf
  have hi := integral_undef hf
  rw [product_integral d hd] at hi
  have hp : 0 < ∏ i, √(1/(1-d i)) := by
    apply Finset.prod_pos
    intro i _
    have : 0 < 1-d i := sub_pos.mpr (hd i)
    positivity
  exact ne_of_gt hp hi

theorem margin_integral (d : ι → ℝ) (hd : ∀ i, d i ≤ 61/62) :
    (∫ z : ι → ℝ, normalProduct d z) ≤ (√62)^(Fintype.card ι) := by
  rw [product_integral d (fun i => by linarith [hd i]), ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun i _ => sqrt_nonneg _)
  intro i _
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (by linarith [hd i] : 0 < 1-d i)]
  linarith [hd i]

theorem moment_margin {γ σ : ℝ} (hg : 0 ≤ γ) (h : γ ≤ 15/16) (hs : σ ≤ 61/60) :
    (32/31)*γ*σ ≤ 61/62 := by
  nlinarith only [mul_le_mul_of_nonneg_left hs hg, h]

#print axioms XuGap.LocalIndex.normalTilt
#print axioms XuGap.LocalIndex.normalProduct
#print axioms XuGap.LocalIndex.normal_eq
#print axioms XuGap.LocalIndex.normal_integral
#print axioms XuGap.LocalIndex.product_integral
#print axioms XuGap.LocalIndex.product_finite
#print axioms XuGap.LocalIndex.margin_integral
#print axioms XuGap.LocalIndex.moment_margin

end XuGap.LocalIndex
end
