import Recon.Proof.Partition

/-! Differentiation with the inserted action retained. The holomorphy
proof in Recon.Proof.Partition supplies the exponential estimates. -/

namespace ChargeCalibration
open MeasureTheory Filter Recon.Partition

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {s : X → ℝ} {K : ℝ} {G : X → ℂ}

noncomputable def tilt (s : X → ℝ) (G : X → ℂ) (β : ℂ) (x : X) : ℂ :=
  Complex.exp (β * s x) * G x

omit [MeasurableSpace X] in
theorem tilt_derivative (s : X → ℝ) (G : X → ℂ) (β : ℂ) (x : X) :
    HasDerivAt (fun z => tilt s G z x) ((s x : ℂ) * tilt s G β x) β := by
  have h := ((hasDerivAt_id β).mul_const (s x : ℂ)).cexp.mul_const (G x)
  simpa only [tilt, id, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using h

omit [MeasurableSpace X] in
theorem tilt_bound (hK : ∀ x, |s x| ≤ K) (G : X → ℂ) {β b : ℂ}
    (hb : b ∈ Metric.ball β 1) (x : X) :
    ‖(s x : ℂ) * tilt s G b x‖ ≤ K * Real.exp ((‖β‖ + 1) * K) * ‖G x‖ := by
  have hk := (abs_nonneg _).trans (hK x)
  have hdist : ‖b - β‖ < 1 := by simpa [dist_eq_norm] using hb
  have hn : ‖b‖ ≤ ‖β‖ + 1 := by linarith [norm_le_norm_add_norm_sub' b β]
  have he := (exp_bound hK b x).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hk))
  rw [tilt, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hK x) he (norm_nonneg _) hk) (norm_nonneg _)

theorem differentiate_tilt (hs : Measurable s) (hK : ∀ x, |s x| ≤ K)
    (hG : Integrable G μ) (β : ℂ) :
    Integrable (fun x => (s x : ℂ) * tilt s G β x) μ ∧
    HasDerivAt (fun b : ℂ => ∫ x, tilt s G b x ∂μ)
      (∫ x, (s x : ℂ) * tilt s G β x ∂μ) β := by
  have hi (b : ℂ) : Integrable (tilt s G b) μ := exp_integrable hs hK hG b
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tilt s G) (F' := fun b x => (s x : ℂ) * tilt s G b x)
    (bound := fun x => K * Real.exp ((‖β‖ + 1) * K) * ‖G x‖) one_pos
    (Eventually.of_forall fun b => (hi b).aestronglyMeasurable) (hi β)
    ((Complex.measurable_ofReal.comp hs).aestronglyMeasurable.mul (hi β).aestronglyMeasurable)
    (Eventually.of_forall fun x _ hb => tilt_bound hK G hb x) (hG.norm.const_mul _)
    (Eventually.of_forall fun x b _ => tilt_derivative s G b x)

end ChargeCalibration

#print axioms ChargeCalibration.tilt_derivative
#print axioms ChargeCalibration.tilt_bound
#print axioms ChargeCalibration.differentiate_tilt
