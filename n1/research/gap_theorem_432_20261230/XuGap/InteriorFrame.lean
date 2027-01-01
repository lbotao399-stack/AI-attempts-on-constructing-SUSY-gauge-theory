import XuGap.InteriorBoost
import XuGap.ShortTime
import XuGap.TimelikeBand

/-!
# Removing a single fixed time smear on the boosted timelike subspace
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector b is the point field on the vacuum projected to energy at most one.
The full time-smoothed vacuum and adjoint vectors are v and w. -/
structure InteriorFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : SpatialSpectrum H
  R : ℝ
  b : H
  v : H
  w : H
  orbit : VacuumOrbit T R v w
  flow : BandFlow H 1
  f : ContDiffBump (0 : ℝ)
  short : 4*1*f.rOut ≤ 1
  smear : T.P {p | p.1 ≤ 1} v = timeAverage f flow.U b
  subset : ∀ S, MeasurableSet S → S ⊆ {p | p.1 ≤ 1} →
    ∀ x, T.P S (T.P {p | p.1 ≤ 1} x) = T.P S x
  comm : ∀ S, MeasurableSet S → ∀ t x, T.P S (flow.U t x) = flow.U t (T.P S x)

variable [CompleteSpace H] (B : InteriorFrame H)

theorem InteriorFrame.remove {S : Set (ℝ × Spatial)} (hm : MeasurableSet S)
    (hs : S ⊆ {p | p.1 ≤ 1}) : ‖B.T.P S B.b‖ ≤ 2 * ‖B.T.P S B.v‖ := by
  have h : B.T.P S B.v = timeAverage B.f B.flow.U (B.T.P S B.b) := by
    rw [← B.subset S hm hs B.v,B.smear,timeAverage_apply B.f B.flow.cont,
      timeAverage_apply B.f B.flow.cont,← (B.T.P S).integral_comp_comm
        (timeAverage_integrable B.f (B.flow.cont.clm_apply continuous_const))]
    simp_rw [← Complex.coe_smul,map_smul,B.comm S hm]
  rw [h]
  apply timeAverage_removal B.f B.flow.cont
  intro t ht
  have h' : ‖B.flow.U t - 1‖ ≤ 1/2 := by
    linarith [B.flow.distance t,B.short]
  rw [norm_sub_rev]
  have u := (B.flow.U t - 1).le_of_opNorm_le h' (B.T.P S B.b)
  simpa only [sub_apply,one_apply_eq_self,one_div,
    inv_mul_eq_div] using u

theorem InteriorFrame.strict :
    Tendsto (fun E => ‖B.T.P (boostedInterior E) B.b‖ / E) (𝓝[>] 0) (𝓝 0) := by
  have h := (B.orbit.restrict_zero boostedInterior fun _ he he' =>
    ⟨boostedInterior_measurable he,boostedInterior_subset he he'⟩).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E he
    exact div_nonneg (norm_nonneg _) (le_of_lt he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (B.remove (boostedInterior_measurable he)
    fun _ hp => (boostedInterior_subset he (le_of_lt he') hp).2.1) (le_of_lt he)

end XuGap
