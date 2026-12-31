import ChargeLimit.MomentKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The Euclidean volume on the joint test space has exactly the
product normalization of the article. We compute the Haar factor on
a Gaussian, also valid for the empty product. -/
noncomputable section
open Paper MeasureTheory SchwartzKernel Complex
open scoped Real
namespace ChargeLimit.Tubes
open Ordered

lemma gaussian_unit (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (∫ x : V, exp (-(π:ℂ) * (‖x‖:ℂ)^2)) = 1 := by
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm
    (show 0 < (π:ℂ).re by simpa using Real.pi_pos),
    div_self (by exact_mod_cast Real.pi_ne_zero),Complex.one_cpow]

variable {k : ℕ}

lemma gaussian_bundle (x : Bundle k) :
    ∏ j, exp (-(π:ℂ) * (‖x j‖:ℂ)^2) = exp (-(π:ℂ) * (‖x‖:ℂ)^2) := by
  rw [← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_pow,PiLp.norm_sq_eq_of_L2]
  push_cast
  rfl

lemma volume_formula (f : Points k → ℂ) :
    (∫ x : Bundle k, f x.ofLp) = ∫ x : Points k, f x := by
  obtain ⟨κ,_,hκ⟩ := exists_scale X k
  have h := hκ (fun x => ∏ j, exp (-(π:ℂ) * (‖x j‖:ℂ)^2))
  rw [integral_fintype_prod_volume_eq_prod (ι:=Fin k)
    (fun _ (x : X) => exp (-(π:ℂ) * (‖x‖:ℂ)^2))] at h
  simp only [ee_apply,gaussian_bundle,gaussian_unit,Finset.prod_const_one,mul_one] at h
  exact (hκ f).trans (by rw [← h,one_mul])

lemma integrable_product {f : Points k → ℂ}
    (hi : Integrable (fun x : Bundle k => f x.ofLp)) : Integrable f := by
  let μ := (volume : Measure (Bundle k)).map (ee X k)
  haveI : μ.IsAddHaarMeasure := (ee X k).isAddHaarMeasure_map volume
  have h : Integrable f μ :=
    (ee X k).toHomeomorph.measurableEmbedding.integrable_map_iff.mpr hi
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure (Points k)) μ]
  exact h.smul_measure_nnreal

end ChargeLimit.Tubes
