import ChargeLimit.ProductVolume
import ChargeLimit.PacketSchwartz
import ChargeLimit.FourierScale

/-! Fourier transform and adjunction of product packets in the
normalization of the target. -/
noncomputable section
open Paper MeasureTheory SchwartzKernel FourierTransform Complex
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate
namespace ChargeLimit.Tubes
open Ordered Physical
variable {k : ℕ}

theorem fourier_product (f : Fin k → Test) (x : Bundle k) :
    𝓕 (productTest f) x = ∏ j, 𝓕 (f j) (x j) := by
  let g := fun (j : Fin k) (y : X) =>
    exp (↑(-2 * Real.pi * ⟪y,x j⟫_ℝ) * I) • f j y
  have he (j) : 𝓕 (f j) (x j) = ∫ y, g j y := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  simp_rw [he]
  rw [← integral_fintype_prod_volume_eq_prod g,
    ← volume_formula (fun y => ∏ j, g j (y j)),SchwartzMap.fourier_coe,Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [product_apply,PiLp.inner_apply,g,smul_eq_mul,Finset.prod_mul_distrib,
    ← Complex.exp_sum,← Finset.sum_mul,← ofReal_sum,← Finset.mul_sum]

def reversed (f : Test) : Test :=
  mirror (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : X ≃L[ℝ] X) f)

lemma reversed_apply (f : Test) (x : X) : reversed f x = conj (f (-x)) := rfl

lemma reversed_fourier (f : Test) : 𝓕 (reversed f) = mirror (𝓕 f) := by
  ext x
  change 𝓕 (reversed f) x = conj (𝓕 f x)
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq',
    ← integral_conj,← integral_neg_eq_self _ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [reversed_apply,neg_neg,smul_eq_mul,map_mul,← Complex.exp_conj,inner_neg_left,
    conj_ofReal,conj_I]
  push_cast
  ring_nf

end ChargeLimit.Tubes
