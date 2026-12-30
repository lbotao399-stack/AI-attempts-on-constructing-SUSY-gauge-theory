import XuGap.WardMassOrderPair

/-!
# The order comparison sees every common component
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

theorem mixed_tangent (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : Measurable f) (hc : 0 ≤ c)
    (pi : Integrable p μ) (qi : Integrable q μ) (mi : Integrable (middle p q) μ)
    (z : ℝ) :
    z * (∫ x, middle p q x ∂μ)^2 ≤ z^2 * crossing μ p q f c +
      (∫ x, p x ∂μ) * (∫ y, q y ∂μ) := by
  have hi := hit_integrable pi qi hf c
  have hq1 := hi.add hi.swap
  have hq3 : Integrable (fun a : X × X => p a.1 * q a.2 + p a.2 * q a.1) (μ.prod μ) :=
    (pi.mul_prod qi).add (pi.mul_prod qi).swap
  have h := integral_mono ((mi.mul_prod mi).const_mul (2*z))
    ((hq1.const_mul (z^2)).add hq3) (pair_bound hp hq f hc z)
  rw [integral_const_mul,integral_prod_mul,integral_add' (hq1.const_mul _) hq3,
    integral_const_mul,integral_add' hi hi.swap] at h
  have hswap : ∫ a, p a.2 * q a.1 ∂μ.prod μ = (∫ x, p x ∂μ) * (∫ y, q y ∂μ) :=
    (integral_prod_swap (μ := μ) (ν := μ) (fun a : X × X => p a.1*q a.2)).trans
      (integral_prod_mul p q)
  have ha : Integrable (fun a : X × X => p a.2 * q a.1) (μ.prod μ) := (pi.mul_prod qi).swap
  rw [integral_add (pi.mul_prod qi) ha,hswap,integral_prod_mul] at h
  simp only [Function.comp_apply,integral_prod_swap] at h
  unfold crossing
  linarith only [h]

theorem optimize_mixed {B C D : ℝ} (hd : 0 < D) (hc : 0 ≤ C)
    (h : ∀ z : ℝ, z*B^2 ≤ z^2*C+D) : B^4 ≤ 4*C*D := by
  by_cases hb : B = 0
  · rw [hb,zero_pow (by decide : 4 ≠ 0)]
    positivity
  let z := (2*D)/(B^2)
  have he : z*B^2 = 2*D := div_mul_cancel₀ _ (pow_ne_zero _ hb)
  have hr : D ≤ z^2*C := by linarith only [he,h z]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ z^2*C*B^4 := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (z*B^2)^2*C := by ring
    _ = _ := by rw [he]; ring

#print axioms XuGap.WardMassOrder.mixed_tangent
#print axioms XuGap.WardMassOrder.optimize_mixed

end XuGap.WardMassOrder
