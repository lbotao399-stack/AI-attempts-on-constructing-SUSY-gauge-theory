import ActualFreeRadialResidues432
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The actual radial measure in physical E4 is derived from the
unit-ball volume, not an independent angular probability fit.
For a radial cutoff derivative on a positive annulus the
one-letter flux uses the exact density 2π² r³ dr. -/
namespace ChargeCalibration
open GoT MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

def radiusLaw : Measure ℝ := (volume : Measure E4).map norm

def radiusDensity : Measure ℝ :=
  volume.withDensity (fun r=>ENNReal.ofReal (2*Real.pi^2*(max r 0)^3))

theorem actual_E4_ball_volume (r : ℝ) :
    (volume : Measure E4) (closedBall (0:E4) r) =
      (ENNReal.ofReal r)^4*ENNReal.ofReal (Real.pi^2/2) := by
  rw [InnerProductSpace.volume_closedBall_of_dim_even (k:=2) (by simp [E4]) (0:E4) r]
  norm_num [E4]

theorem radiusLaw_Ioc_pos (a b : ℝ) (ha : 0≤a) (hab : a<b) :
    radiusLaw (Ioc a b)=ENNReal.ofReal ((Real.pi^2/2)*(b^4-a^4)) := by
  rw [radiusLaw,Measure.map_apply continuous_norm.measurable measurableSet_Ioc]
  have h : norm ⁻¹' Ioc a b = closedBall (0:E4) b \ closedBall 0 a := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_diff,mem_closedBall,dist_zero_right,not_le]
    tauto
  rw [h,measure_diff (closedBall_subset_closedBall hab.le) measurableSet_closedBall.nullMeasurableSet
    (isCompact_closedBall.measure_ne_top)]
  rw [actual_E4_ball_volume,actual_E4_ball_volume]
  have hb : 0≤b := ha.trans hab.le
  rw [←ENNReal.ofReal_pow ha,←ENNReal.ofReal_pow hb,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_sub (by positivity)]
  congr 1
  ring

/-- Polynomial density integrated on a positive annulus. -/
theorem radiusDensity_Ioc_pos (a b : ℝ) (ha : 0≤a) (hab : a<b) :
    radiusDensity (Ioc a b)=ENNReal.ofReal ((Real.pi^2/2)*(b^4-a^4)) := by
  rw [radiusDensity,withDensity_apply _ measurableSet_Ioc]
  have hEq : ∀ᵐ r ∂(volume.restrict (Ioc a b)),
      ENNReal.ofReal (2*Real.pi^2*(max r 0)^3)=ENNReal.ofReal (2*Real.pi^2*r^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [max_eq_left (ha.trans hr.1.le)]
  rw [lintegral_congr_ae hEq]
  have hi : Integrable (fun r:ℝ=>2*Real.pi^2*r^3) (volume.restrict (Ioc a b)) :=
    ((continuous_const.mul (continuous_id.pow 3)).continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact (Icc a b))).mono_set Ioc_subset_Icc_self
  have hnon : ∀ᵐ r ∂(volume.restrict (Ioc a b)),0≤2*Real.pi^2*r^3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    positivity
  rw [←ofReal_integral_eq_lintegral_ofReal hi hnon]
  rw [←intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_const_mul,integral_pow]
  congr 1
  ring

/-- No negative radius and the origin has zero volume. These two
facts extend the exact positive-annulus identity to all intervals. -/
theorem radiusLaw_nonpos (b : ℝ) (hb : b≤0) : radiusLaw (Iic b)=0 := by
  rw [radiusLaw,Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  have h : norm ⁻¹' Iic b ⊆ ({0}:Set E4) := by
    intro x hx
    exact mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm (show ‖x‖≤b from hx).trans hb (norm_nonneg _)))
  exact measure_mono_null h (measure_singleton _)

theorem radiusDensity_nonpos (b : ℝ) (hb : b≤0) : radiusDensity (Iic b)=0 := by
  rw [radiusDensity,withDensity_apply _ measurableSet_Iic]
  apply lintegral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with r hr
  rw [max_eq_right (hr.trans hb)]
  simp

theorem radiusLaw_interval_finite {a b : ℝ} (hab : a<b) : radiusLaw (Ioc a b)≠∞ := by
  rw [radiusLaw,Measure.map_apply continuous_norm.measurable measurableSet_Ioc]
  have h : norm ⁻¹' Ioc a b ⊆ closedBall (0:E4) b := by
    intro x hx
    exact mem_closedBall.mpr (by simpa using hx.2)
  exact ne_of_lt ((measure_mono h).trans_lt isCompact_closedBall.measure_lt_top)

theorem radiusLaw_eq_density : radiusLaw=radiusDensity := by
  apply Measure.ext_of_Ioc' _ _ (fun _ _ h=>radiusLaw_interval_finite h)
  intro a b hab
  by_cases hb : b≤0
  · rw [measure_mono_null Ioc_subset_Iic_self (radiusLaw_nonpos b hb),
        measure_mono_null Ioc_subset_Iic_self (radiusDensity_nonpos b hb)]
  by_cases ha : 0≤a
  · rw [radiusLaw_Ioc_pos a b ha hab,radiusDensity_Ioc_pos a b ha hab]
  have ha' : a<0 := lt_of_not_ge ha
  have hb' : 0<b := lt_of_not_ge hb
  have hpart : Ioc a b=Ioc a 0∪Ioc 0 b := by
    ext r
    simp only [mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases hr : r≤0
      · exact Or.inl ⟨h.1,hr⟩
      · exact Or.inr ⟨lt_of_not_ge hr,h.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hb'.le⟩
      · exact ⟨ha'.trans h.1,h.2⟩
  have hdis : Disjoint (Ioc a 0) (Ioc 0 b) := by
    apply Set.disjoint_left.mpr
    intro r h1 h2
    exact (not_lt_of_ge h1.2) h2.1
  rw [hpart,measure_union hdis measurableSet_Ioc,measure_union hdis measurableSet_Ioc,
    measure_mono_null Ioc_subset_Iic_self (radiusLaw_nonpos 0 le_rfl),
    measure_mono_null Ioc_subset_Iic_self (radiusDensity_nonpos 0 le_rfl),
    zero_add,zero_add,radiusLaw_Ioc_pos 0 b le_rfl hb',radiusDensity_Ioc_pos 0 b le_rfl hb']

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_E4_ball_volume
#print axioms ChargeCalibration.radiusLaw_eq_density
