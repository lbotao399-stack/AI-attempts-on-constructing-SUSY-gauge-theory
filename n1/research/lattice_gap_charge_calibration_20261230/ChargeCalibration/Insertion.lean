import ChargeCalibration.Plaquettes

namespace ChargeCalibration
open MeasureTheory Recon.Partition XuGap.ActualFiniteSU2OverlapU01

variable {n : ℕ}

noncomputable def partitionValue (p : Config n → Squares n) (B : Config n → ℂ) (β : ℝ) :=
  (∫ U, (density (p U) β : ℂ) * B U ∂linkMeasure n).re

noncomputable def inserted (p : Config n → Squares n) (B : Config n → ℂ) (β : ℝ) :=
  (∫ U, (bare (p U) : ℂ) * ((density (p U) β : ℂ) * B U) ∂linkMeasure n).re

theorem extract_count (p : Config n → Squares n) {f : Config n → ℂ}
    (hf : Integrable f (linkMeasure n))
    (hs : Integrable (fun U => (action (p U) : ℂ) * f U) (linkMeasure n)) :
    (∫ U, (action (p U) : ℂ) * f U ∂linkMeasure n).re =
    count n * (∫ U, f U ∂linkMeasure n).re -
      (∫ U, (bare (p U) : ℂ) * f U ∂linkMeasure n).re := by
  simp only [bare_eq, Complex.ofReal_sub, sub_mul]
  rw [integral_sub (hf.const_mul _) hs, integral_const_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For either choice of plaquette and fermion law. The input at zero
coupling already contains the collars, and can vanish. -/
theorem insertion_formula (p : Config n → Squares n) (B : Config n → ℂ)
    (hp : ∀ x μ ν, Continuous fun U => p U x μ ν)
    (hB : Integrable (fun U => (density (p U) 0 : ℂ) * B U) (linkMeasure n)) (β : ℝ) :
    HasDerivAt (partitionValue p B)
      (count n * partitionValue p B β - inserted p B β) β := by
  let s := fun U => action (p U)
  let G := fun U => (density (p U) 0 : ℂ) * B U
  have hc : Continuous s := continuous_action p hp
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hk : ∀ U, |s U| ≤ K := fun U => hK U (Set.mem_univ U)
  have he (b : ℝ) : tilt s G (b : ℂ) = fun U => (density (p U) b : ℂ) * B U := by
    funext U
    rw [density_exp (p U) b, mul_assoc]
    rfl
  obtain ⟨hs, hd⟩ := differentiate_tilt (G := G) hc.measurable hk hB (β : ℂ)
  have ht := hd.real_of_complex
  have hi : Integrable (tilt s G (β : ℂ)) (linkMeasure n) :=
    exp_integrable hc.measurable hk hB _
  simp only [he] at hi hs ht
  exact ht.congr_deriv (extract_count p hi hs)

end ChargeCalibration

#print axioms ChargeCalibration.extract_count
#print axioms ChargeCalibration.insertion_formula
