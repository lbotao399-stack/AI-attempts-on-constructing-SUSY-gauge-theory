import ChargeLimit.Modulate

/-! Multiplication by a pullback of an inverse Fourier transform
equals integration of modulations. Both the integrability and the
interchange with the tempered distribution are established here. -/
noncomputable section
open Filter MeasureTheory SchwartzKernel Complex FourierTransform
open scoped ContDiff SchwartzMap InnerProductSpace Topology FourierTransform
namespace ChargeLimit.Tubes

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

def multiplier (K : V →L[ℝ] A) (g : 𝓢(A,ℂ)) : 𝓢(V,ℂ) →L[ℂ] 𝓢(V,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (⇑g ∘ K)

lemma mult_apply (K : V →L[ℝ] A) (g : 𝓢(A,ℂ)) (φ : 𝓢(V,ℂ)) (x : V) :
    multiplier K g φ x = g (K x) * φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (g.hasTemperateGrowth.comp K.hasTemperateGrowth) φ x

variable [FiniteDimensional ℝ V] [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]

theorem integrate_waves (F : 𝓢(V,ℂ) →L[ℂ] ℂ) (φ : 𝓢(V,ℂ)) (g : 𝓢(A,ℂ))
    (K : V →L[ℝ] A) (L : A →L[ℝ] V) (h : ∀ x a, ⟪x,L a⟫_ℝ = ⟪a,K x⟫_ℝ) :
    Integrable (fun a => g a * F (modulate φ (L a))) ∧
    (∫ a, g a * F (modulate φ (L a))) = F (multiplier K (𝓕⁻ g) φ) := by
  let G := fun a => g a • modulate φ (L a)
  have hc : Continuous G := g.continuous.smul ((continuous_modulate φ).comp L.continuous)
  have hi (m : ℕ) : Integrable fun a => sn m (G a) := integrable_modulate φ g L m
  have he : (fun a => g a * F (modulate φ (L a))) = fun a => F (G a) :=
    funext fun a => (map_smul F _ _).symm
  rw [he]
  refine ⟨integrable_clm G hc hi F,integral_clm G hc _ (fun x => ?_) hi F⟩
  rw [mult_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change _ = g a * modulate φ (L a) x
  dsimp only
  rw [modulate_apply,wave,h,smul_eq_mul]
  ring

variable [MeasurableSpace V] [BorelSpace V]

theorem transform_modulate (φ : 𝓢(V,ℂ)) (a x : V) :
    𝓕 (modulate φ a) x = 𝓕 φ (x-a) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [modulate_apply,wave,inner_sub_right,smul_eq_mul,smul_eq_mul,mul_comm (φ ξ),← mul_assoc,
    ← Complex.exp_add]
  push_cast
  ring_nf

end ChargeLimit.Tubes
