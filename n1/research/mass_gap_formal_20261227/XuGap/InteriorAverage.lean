import XuGap.MassWindows
import XuGap.BandSplit

/-!
# Keep the invariant mass window in the angular argument

The small longitudinal part uses the original spatial density bound.
For the other part, rotate the test and the cap as in C.2, but apply
the counting inequality to the measure restricted to a mass window.
The error vector remains a difference of *local* vectors.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SpatialSpectrum H} {R E d ε δ : ℝ} {v w : H}

theorem VacuumOrbit.high_slice (A : VacuumOrbit T R v w) (b : ℝ) (n : ℕ)
    (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (ha : 0 < δ) (hδ : δ ≤ 1/2)
    (h : ∀ u a, |u| < δ → |a| < δ → vacuumCost R (v-A.V u a v) (w-A.V u a w) ≤ ε) :
    (T.μ v).real (highBand E d ∩ massSlice b n) / E^2 ≤
      2*ε + 128*(T.μ v).real (massSlice b n)/(δ*d)^2 := by
  letI := T.finite v
  let μ := (T.μ v).restrict (massSlice b n)
  have hm := slice_measurable b n
  have hc : μ.real (coneStrip (2*E^2)) ≤ (T.μ v).real (massSlice b n) := by
    unfold μ
    rw [measureReal_restrict_apply' hm]
    exact measureReal_mono inter_subset_right
  refine le_trans (cap_average μ he he' hd ha hδ ?_)
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)))
  intro i
  let u := capStep E d i.1
  let a := capStep E d i.2
  have hua : u^2+a^2 ≤ 1 := capStep_disk he hd hδ i.1 i.2
  have hu : |u| < δ := by
    obtain ⟨u₀,u₁⟩ := capStep_range he hd i.1
    exact (abs_of_nonneg u₀).trans_lt u₁
  have ha' : |a| < δ := by
    obtain ⟨a₀,a₁⟩ := capStep_range he hd i.2
    exact (abs_of_nonneg a₀).trans_lt a₁
  have hw := (highBand_measurable E d).inter hm
  have hz := band_density (A.diff hua) hw (fun _ hp => hp.1.1) he zero_lt_one
    (fun _ hp => hp.1.1.2.1)
  rw [mul_one] at hz
  have hs := T.split_vector hw v (A.V u a v)
  rw [A.cov u a hua _ hw,slice_rotation] at hs
  unfold μ
  rw [measureReal_restrict_apply' hm]
  refine hs.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hz.trans (mul_le_mul_of_nonneg_right (h u a hu ha') (sq_nonneg _))) (by norm_num)

theorem VacuumOrbit.bound_slice (A : VacuumOrbit T R v w) (b : ℝ) (n : ℕ)
    (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (ha : 0 < δ) (hδ : δ ≤ 1/2)
    (h : ∀ u a, |u| < δ → |a| < δ → vacuumCost R (v-A.V u a v) (w-A.V u a w) ≤ ε) :
    (T.μ v).real (thinBand E ∩ massSlice b n) / E^2 ≤
      vacuumCost R v w * d + 2*ε + 128*(T.μ v).real (massSlice b n)/(δ*d)^2 := by
  letI := T.finite v
  have hc : thinBand E ∩ massSlice b n ⊆ lowBand E d ∪ (highBand E d ∩ massSlice b n) := by
    rintro p ⟨hp,hm⟩
    rcases lt_or_ge p.1 d with h'|h'
    · exact Or.inl ⟨hp,h'⟩
    · exact Or.inr ⟨⟨hp,h'⟩,hm⟩
  have hr := (measureReal_mono (μ := T.μ v) hc).trans (measureReal_union_le _ _)
  have hl := band_density A.locality (lowBand_measurable E d) Set.inter_subset_left he hd
    (fun _ hp => le_of_lt hp.2)
  refine (div_le_div_of_nonneg_right hr (sq_nonneg _)).trans ?_
  rw [add_div,add_assoc]
  exact add_le_add ((div_le_iff₀ (by positivity)).mpr hl)
    (A.high_slice b n he he' hd ha hδ h)

#print axioms XuGap.VacuumOrbit.high_slice
#print axioms XuGap.VacuumOrbit.bound_slice
end XuGap
