import Su2Construction.AxialTrace
import Su2Construction.AxialWard
import Su2Construction.CenterReflect
import Su2Construction.Normalization
import LatticeLinks.Support

/-! The actual subdivision theorem controls every exact center probe.
The index assertion extends to the frontier before any integration. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable (r : FixedRegulator) (η : Link r.geometry.n → ZMod 2)

theorem lifted_weight (U : r.gaugeConfig) :
    gaugeDensity r.beta (centerLift η * U) = backgroundWeight r.beta (coboundary η) U := by
  have h := lift_weight 0 η (centerLift η * U) r.beta
  rw [zero_add,lift_involutive,zero_weight] at h
  exact h.symm

theorem exact_sign (U : r.gaugeConfig)
    (ha : U ∈ closure {V | backgroundWeight r.beta (coboundary η) V ≠ 0}) :
    Complex.I ^ modeCount r U = 1 := by
  rw [← extended_phase r U ha]
  have hc : Continuous (fun V : r.gaugeConfig =>
      Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (extendedAxial V).trace)) :=
    (continuous_const.mul continuous_extendedAxial.matrix_trace).cexp
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) ha
  intro V hv
  change backgroundWeight r.beta (coboundary η) V ≠ 0 at hv
  rw [← lifted_weight r η] at hv
  change Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (extendedAxial V).trace) = 1
  have hz : backgroundWeight r.beta 0 (centerLift η * V) ≠ 0 := by rwa [zero_weight]
  rw [← extended_lift η,extended_phase r (B := 0) _ (subset_closure hz)]
  rcases quarter_dichotomy r _ hv with ⟨_,h⟩|⟨h,_⟩
  · exact h
  exact (h (LatticeLinks.four r _ hv)).elim

theorem exact_index (U : r.gaugeConfig)
    (ha : U ∈ closure {V | backgroundWeight r.beta (coboundary η) V ≠ 0}) :
    (4:ℤ) ∣ indexValue r U ∧ (4:ℕ) ∣ modeCount r U ∧
      ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 := by
  have hd : ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 := by
    rw [bg_quarter_det r U ha,exact_sign r η U ha,inv_one]
  have h := (bg_quarter_iff r U ha).mp hd
  obtain ⟨l,e⟩ := bg_index_mod_four r U ha
  exact ⟨h,by omega,hd⟩

theorem physical_four (U : r.gaugeConfig) (ha : U ∈ closure {V | gaugeDensity r.beta V ≠ 0}) :
    (4:ℤ) ∣ indexValue r U ∧ (4:ℕ) ∣ modeCount r U ∧
      ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 := by
  apply exact_index r 0
  simpa only [show coboundary (0 : Link r.geometry.n → ZMod 2) = 0 by
    funext x i j; simp [coboundary],zero_weight] using ha

theorem physical_sign (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    Complex.I ^ modeCount r U = 1 := by
  obtain ⟨k,hk⟩ := (physical_four r U (subset_closure ha)).2.1
  rw [hk,pow_mul,Complex.I_pow_four,one_pow]

theorem physical_even_partition (m : ℝ) :
    denominator (n := r.geometry.n) r.beta (-m) =
      denominator (n := r.geometry.n) r.beta m := by
  unfold denominator
  apply integral_congr_ae
  filter_upwards with U
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [mass_change_vacuum r U h,physical_sign r U h,mul_one]

theorem all_real_partition (m : ℝ) :
    (denominator (n := r.geometry.n) r.beta m).im = 0 ∧
      0 < (denominator (n := r.geometry.n) r.beta m).re := by
  have he : denominator (n := r.geometry.n) r.beta m =
      denominator (n := r.geometry.n) r.beta |m| := by
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,physical_even_partition]
  rw [he]
  have h := partition_law r |m| (abs_nonneg m)
  exact ⟨h.2.1,h.2.2.1⟩

theorem physical_quarter (q : ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :
    measured r masslessTuning (rotateSource r q (Complex.I * ((Real.pi / 2:ℝ):ℂ))) c S =
    measured r masslessTuning q c S := by
  unfold measured
  apply integral_congr_ae
  filter_upwards with U
  by_cases h : gaugeDensity r.beta U = 0
  · simp [coefficient,h]
  simp only [coefficient,rotateSource,rotated_word r U h,quarter_index r U h,physical_sign r U h,mul_one]

end XuGap.Su2Construction
end
