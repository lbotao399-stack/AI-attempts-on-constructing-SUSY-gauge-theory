import ChargeLimit.ConeCut

/-! The phase as a complex-linear map of the complex spacetime
configuration with values in real-linear forms on momentum space.
The factor 2π converts cycles to radians. -/
noncomputable section
open Paper Complex SchwartzKernel
open scoped Real SchwartzMap InnerProductSpace ContDiff
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ}

private def continuousForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℂ) : V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap L

def exponentAt (z : ComplexPoints k) : Bundle k →L[ℝ] ℂ :=
  continuousForm
    { toFun := fun ξ => (2*π*I) * ∑ j, ∑ μ, z j μ * (ξ j μ:ℂ)
      map_add' := by
        intro x y
        simp only [PiLp.add_apply,ofReal_add,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [PiLp.smul_apply,smul_eq_mul,ofReal_mul,RingHom.id_apply,Complex.real_smul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
        ring }

lemma exponentAt_apply (z : ComplexPoints k) (ξ : Bundle k) :
    exponentAt z ξ = (2*π*I) * ∑ j, ∑ μ, z j μ * (ξ j μ:ℂ) := rfl

def exponent (k : ℕ) : ComplexPoints k →L[ℂ] (Bundle k →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := exponentAt
      map_add' := by
        intro z w
        ext1 x
        simp [exponentAt_apply,add_mul,Finset.sum_add_distrib,mul_add]
      map_smul' := by
        intro c z
        ext1 x
        simp only [exponentAt_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          smul_apply,mul_assoc,← Finset.mul_sum]
        ring }

lemma exponent_apply (z : ComplexPoints k) (ξ : Bundle k) :
    exponent k z ξ = (2*π*I) * ∑ j, ∑ μ, z j μ * (ξ j μ:ℂ) := rfl

lemma exponent_real (z : ComplexPoints k) (ξ : Bundle k) :
    (exponent k z ξ).re = -(2*π) * ⟪imaginary z,ξ⟫_ℝ := by
  rw [exponent_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.im_sum,imaginary,PiLp.inner_apply,
    mul_comm]

lemma phase_smooth (k : ℕ) :
    ContDiff ℝ ∞ (fun z : ComplexPoints k × Bundle k => exponent k z.1 z.2) :=
  ((exponent k).contDiff.restrict_scalars ℝ |>.comp contDiff_fst).clm_apply contDiff_snd

def vertical (k : ℕ) (t : ℝ) : ComplexPoints k := shifted t (0 : Points k)

lemma vertical_smul (k : ℕ) (t : ℝ) : vertical k t = (t:ℂ) • vertical k 1 := by
  funext j μ
  by_cases h : μ = 3 <;> simp [vertical,shifted,h,mul_assoc]

lemma vertical_tube (k : ℕ) {t : ℝ} (ht : 0 < t) : vertical k t ∈ tube k :=
  shifted_inside ht _

lemma exponent_shift (t : ℝ) (x ξ : Bundle k) :
    exponent k (shifted t x.ofLp) ξ =
      exponent k (vertical k t) ξ + ((2*π * ⟪ξ,x⟫_ℝ : ℝ) : ℂ) * I := by
  have he : shifted t x.ofLp = vertical k t + (fun j μ => (x j μ:ℂ)) := by
    funext j μ
    simp [vertical,shifted,sub_eq_add_neg,add_comm]
  rw [he,map_add,add_apply,exponent_apply,exponent_apply]
  congr 1
  rw [real_inner_comm x ξ]
  simp only [PiLp.inner_apply,Real.inner_apply]
  push_cast
  ring

end ChargeLimit.Tubes
