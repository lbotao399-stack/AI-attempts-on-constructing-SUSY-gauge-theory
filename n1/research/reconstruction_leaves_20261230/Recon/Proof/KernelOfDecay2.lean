import Recon.Proof.KernelOfDecay1

/-! # Helper for `KernelOfDecay`: the kernel is the Fourier transform of a decaying function of `k` momenta -/

noncomputable section
open scoped ContDiff SchwartzMap Topology FourierTransform InnerProductSpace Real
open MeasureTheory Filter Complex Module SchwartzKernel

namespace Recon.Smooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {k : ℕ}

/-- The pairing `∑ j, ⟨p j, x j⟩`. -/
def pairing (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) : (Fin k → V) →L[ℝ] (Fin k → V) →L[ℝ] ℝ :=
  ∑ j, (innerSL ℝ).bilinearComp (ContinuousLinearMap.proj j) (ContinuousLinearMap.proj j)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pairing_apply (p x : Fin k → V) : pairing V k p x = ∑ j, ⟪p j, x j⟫_ℝ := by
  simp [pairing, ContinuousLinearMap.sum_apply]

/-- The kernel. -/
def kern (F : (Fin k → V) → ℂ) : (Fin k → V) → ℂ := VectorFourier.fourierIntegral 𝐞 volume (pairing V k).toLinearMap₂ F

theorem kern_smooth {F : (Fin k → V) → ℂ} (hF : Continuous F) (h : ∀ N : ℕ, ∃ C : ℝ, ∀ p, (1 + ‖p‖) ^ N * ‖F p‖ ≤ C) : ContDiff ℝ ∞ (kern F) := by
  haveI : (volume : Measure (Fin k → V)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  refine VectorFourier.contDiff_fourierIntegral (N := ⊤) (pairing V k) fun n _ => ?_
  refine (integrable_moment volume hF h n).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr; linarith

/-- The Fourier transform of a product. -/
theorem fourier_prod (f : Fin k → 𝓢(V, ℂ)) (p : Fin k → V) :
    VectorFourier.fourierIntegral 𝐞 volume (pairing V k).toLinearMap₂ (fun x => ∏ j, f j (x j)) p = ∏ j, 𝓕 (f j : V → ℂ) (p j) := by
  simp only [Real.fourierIntegral_eq']
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change 𝐞 (-(pairing V k x p)) • (∏ j, f j (x j)) = _
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, pairing_apply]
  congr 2
  rw [← Finset.sum_mul]; congr 1
  push_cast
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem kern_pair {F : (Fin k → V) → ℂ} (hF : Continuous F) (h : ∀ N : ℕ, ∃ C : ℝ, ∀ p, (1 + ‖p‖) ^ N * ‖F p‖ ≤ C) (f : Fin k → 𝓢(V, ℂ)) :
    ∫ p : Fin k → V, (∏ j, 𝓕 (f j : V → ℂ) (p j)) • F p = ∫ x : Fin k → V, kern F x * ∏ j, f j (x j) := by
  haveI : (volume : Measure (Fin k → V)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have iF : Integrable F volume := by
    refine (integrable_moment volume hF h 0).mono' hF.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [pow_zero, one_mul]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure (Fin k → V))) (ν := (volume : Measure (Fin k → V)))
    (L := (pairing V k).toLinearMap₂) (f := fun x => ∏ j, f j (x j)) (g := F) Real.continuous_fourierChar
    (pairing V k).continuous₂ (Integrable.fintype_prod fun j => (f j).integrable) iF
  simp_rw [fourier_prod] at key
  rw [key]
  have fl : (pairing V k).toLinearMap₂.flip = (pairing V k).toLinearMap₂ := by
    refine LinearMap.ext₂ fun p x => ?_
    change pairing V k x p = pairing V k p x
    simp only [pairing_apply, real_inner_comm]
  rw [fl]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end Recon.Smooth
