import SectorWilson

/-! # Quadratic suppression of the remaining zero-sector mass tail -/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open MeasureTheory Polynomial
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

theorem neutral_mass_tail (U : GaugeField N) (hu : Regular U) (hv : latticeIndex cut U = 0)
    {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖gluinoIntegral cut U (s*m) 0‖ - ‖gluinoIntegral cut U 0 0‖ ≤
      s^2 * (‖gluinoIntegral cut U m 0‖ - ‖gluinoIntegral cut U 0 0‖) := by
  have h1 : (massPoly cut U).coeff 1 = 0 := by
    apply axial_mass_zero cut U hu
    rintro ⟨l,hl,he⟩
    rw [hv] at he
    interval_cases l <;> norm_num at he
  rw [massPoly_norm cut U hu (mul_nonneg hs hm),massPoly_norm cut U hu hm,
    massPoly_norm cut U hu le_rfl,eval_eq_sum_range,eval_eq_sum_range (p:=massPoly cut U) m,
    eval_eq_sum_range (p:=massPoly cut U) 0,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j < 2
  · interval_cases j <;> simp [h1]
  rw [zero_pow (by omega : j ≠ 0),mul_zero,sub_zero,sub_zero,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs1 (by omega))
    (mul_nonneg (massPoly_nonneg cut U hu _) (pow_nonneg hm _))

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem zeroSector_quadratic {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    zeroSector cut μ (s*m) ≤ massPartition cut μ 0 + s^2 * zeroSector cut μ m := by
  have hi {x : ℝ} (hx : 0 ≤ x) :
      Integrable (fun U => if latticeIndex cut (fermionLinks U) = 0
        then ‖gluinoIntegral cut (fermionLinks U) x 0‖ else 0) μ := by
    simpa using chargeSector_integrable cut h hx 0 (by simp)
  have hf := (gluino_mass_integrable cut h 0).norm
  unfold zeroSector massPartition
  rw [← integral_const_mul,← integral_add hf ((hi hm).const_mul (s^2))]
  refine integral_mono_ae (hi (mul_nonneg hs hm)) (hf.add ((hi hm).const_mul (s^2))) ?_
  filter_upwards [h] with U hu
  by_cases hv : latticeIndex cut (fermionLinks U) = 0
  · simp only [hv,ite_true]
    linarith only [neutral_mass_tail cut _ hu hv hm hs hs1,
      mul_nonneg (sq_nonneg s) (norm_nonneg (gluinoIntegral cut (fermionLinks U) 0 0))]
  · simp only [if_neg hv,mul_zero,add_zero]
    exact norm_nonneg _

end
end Paper.Occupied
