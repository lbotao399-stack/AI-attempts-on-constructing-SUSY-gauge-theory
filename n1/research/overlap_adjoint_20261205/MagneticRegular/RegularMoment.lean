import RegularDual

/-!
# Integrable moments of all orders from localized polynomial estimates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform
open MeasureTheory Topology Filter
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4800

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
variable {f g : V → ℂ}

theorem regular_moments (c : Continuous g)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ p, (1+‖p‖)^n * ‖g p‖ ≤ C) (n : ℕ) :
    Integrable (fun p => ‖p‖ ^ n * ‖g p‖) := by
  let k := Module.finrank ℝ V + 1
  obtain ⟨C,q⟩ := h (k+n)
  have u : Integrable (fun p : V => (1+‖p‖)^(-(k:ℝ))) :=
    integrable_one_add_norm (by unfold k; push_cast; linarith)
  apply (u.const_mul C).mono' ((continuous_norm.pow n).mul c.norm).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),Real.rpow_natCast,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm _ ((1+‖p‖)^k),←mul_assoc]
  have t := q p
  rw [pow_add] at t
  refine le_trans ?_ t
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem regular_density (a : Integrable f)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ p, (1+‖p‖)^n * ‖𝓕 f p‖ ≤ C) :
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ᵐ x, f x = g x := by
  have c : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ V) Real.continuous_fourierChar
      continuous_inner a
  have z := regular_moments c h
  have m : Integrable (𝓕 f) := by
    rw [←integrable_norm_iff c.aestronglyMeasurable]
    simpa using z 0
  have d : ContDiff ℝ ∞ (𝓕 (𝓕 f)) :=
    Real.contDiff_fourierIntegral (N:=⊤) (fun n _ => z n)
  have v : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    simp_rw [show 𝓕⁻ (𝓕 f) = (fun x => 𝓕 (𝓕 f) (-x)) from
      funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)]
    exact d.comp contDiff_neg
  exact ⟨_,v,regular_inversion a m v.continuous⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_moments
#print axioms XuGap.MagneticGrid.regular_density
