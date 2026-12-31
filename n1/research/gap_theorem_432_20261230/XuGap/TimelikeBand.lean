import XuGap.BandSplit

/-!
# Strict timelike vacuum bound for every continuous local odd orbit
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem coneStrip_scaled (μ : Measure (ℝ × Spatial)) [IsFiniteMeasure μ] (δ d : ℝ) :
    Tendsto (fun E : ℝ => 128*μ.real (coneStrip (2*E^2))/(δ*d)^2) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun E : ℝ => 2*E^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h' : Continuous (fun E : ℝ => 2*E^2) := by fun_prop
      simpa using (h'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with E he
      change 0 < E at he
      change 0 < 2*E^2
      positivity
  simpa only [Function.comp_def,mul_zero,zero_div] using
    ((((coneStrip_zero μ).comp h).const_mul 128).div_const ((δ*d)^2))

variable [CompleteSpace H] {T : SpatialSpectrum H} {R : ℝ} {v w : H}

theorem VacuumOrbit.mass_zero (A : VacuumOrbit T R v w) :
    Tendsto (fun E => (T.μ v).real (thinBand E) / E^2) (𝓝[>] 0) (𝓝 0) := by
  letI := T.finite v
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => lt_of_lt_of_le ha (by positivity)
  intro a ha
  have h₀ : Tendsto (fun d => vacuumCost R v w * d) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h'.const_mul (vacuumCost R v w)
  obtain ⟨d,hd,hd'⟩ := (eventually_mem_nhdsWithin.and
    (h₀.eventually (gt_mem_nhds (by positivity : 0 < a/3)))).exists
  obtain ⟨δ,hδ,hδ',h⟩ := A.small_cost (by positivity : 0 < a/6)
  have h₁ := (coneStrip_scaled (T.μ v) δ d).eventually (gt_mem_nhds (by positivity : 0 < a/3))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),h₁]
    with E he he' hs
  refine lt_of_le_of_lt (A.bound he (le_of_lt he') hd hδ hδ' h) ?_
  change vacuumCost R v w * d < a/3 at hd'
  change 128*(T.μ v).real (coneStrip (2*E^2))/(δ*d)^2 < a/3 at hs
  linarith

theorem VacuumOrbit.norm_zero (A : VacuumOrbit T R v w) :
    Tendsto (fun E => ‖T.P (thinBand E) v‖ / E) (𝓝[>] 0) (𝓝 0) := by
  have h := A.mass_zero.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with E he
  change 0 < E at he
  rw [T.mass _ (thinBand_measurable E),← div_pow,Real.sqrt_sq (by positivity)]

theorem VacuumOrbit.restrict_zero (A : VacuumOrbit T R v w)
    (S : ℝ → Set (ℝ × Spatial))
    (h : ∀ E, 0 < E → E ≤ 1 → MeasurableSet (S E) ∧ S E ⊆ thinBand E) :
    Tendsto (fun E => ‖T.P (S E) v‖ / E) (𝓝[>] 0) (𝓝 0) := by
  letI := T.finite v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A.norm_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E he
    exact div_nonneg (norm_nonneg _) (le_of_lt he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  obtain ⟨hm,hs⟩ := h E he (le_of_lt he')
  have hle := measureReal_mono (μ := T.μ v) hs
  rw [T.mass _ hm,T.mass _ (thinBand_measurable E)] at hle
  exact div_le_div_of_nonneg_right (le_of_sq_le_sq hle (norm_nonneg _)) (le_of_lt he)

end XuGap
