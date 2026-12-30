import XuGap.CapAverage
import XuGap.VacuumOrbit

/-!
# Density at low energy and disjoint rotations away from zero
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {T : SpatialSpectrum H} {R : ℝ} {v w : H} {E d ε δ : ℝ}

theorem band_density {S : Set (ℝ × Spatial)} (hl : VacuumLocal T R v w)
    (hS : MeasurableSet S) (hs : S ⊆ thinBand E) (he : 0 < E) (hd : 0 < d)
    (hp : ∀ p ∈ S, p.1 ≤ d) :
    (T.μ v).real S ≤ vacuumCost R v w * d * E^2 := by
  have hb : ∀ i, 0 < (![E,E,d] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact he
    · exact he
    · exact hd
  have h (p) (h : p ∈ S) (i : Fin 3) : |p.2 i - (0 : Spatial) i| ≤ ![E,E,d] i := by
    change |p.2 i - 0| ≤ _
    rw [sub_zero]
    fin_cases i
    · exact (hs h).2.2.1
    · exact (hs h).2.2.2.1
    · exact (spatial_abs p.2 2).trans ((hs h).1.le.trans (hp p h))
  refine (T.density hl hS hb h).trans_eq ?_
  change vacuumCost R v w * (E * E * d) = _
  ring

theorem VacuumOrbit.high (A : VacuumOrbit T R v w)
    (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (ha : 0 < δ) (hδ : δ ≤ 1/2)
    (h : ∀ u b, |u| < δ → |b| < δ → vacuumCost R (v-A.V u b v) (w-A.V u b w) ≤ ε) :
    (T.μ v).real (highBand E d) / E^2 ≤ 2*ε + 128*(T.μ v).real (coneStrip (2*E^2))/(δ*d)^2 := by
  letI := T.finite v
  apply cap_average _ he he' hd ha hδ
  intro i
  let u := capStep E d i.1
  let b := capStep E d i.2
  have huv : u^2 + b^2 ≤ 1 := capStep_disk he hd hδ i.1 i.2
  have hu : |u| < δ := by
    obtain ⟨u₀,u₁⟩ := capStep_range he hd i.1
    exact (abs_of_nonneg u₀).trans_lt u₁
  have hb : |b| < δ := by
    obtain ⟨b₀,b₁⟩ := capStep_range he hd i.2
    exact (abs_of_nonneg b₀).trans_lt b₁
  have hm := highBand_measurable E d
  have hz := band_density (A.diff huv) hm Set.inter_subset_left he zero_lt_one
    (fun _ hp => hp.1.2.1)
  rw [mul_one] at hz
  have hs := T.split_vector hm v (A.V u b v)
  rw [A.cov u b huv _ hm] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hz.trans (mul_le_mul_of_nonneg_right (h u b hu hb) (sq_nonneg _))) (by norm_num)

theorem VacuumOrbit.bound (A : VacuumOrbit T R v w)
    (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (ha : 0 < δ) (hδ : δ ≤ 1/2)
    (h : ∀ u b, |u| < δ → |b| < δ → vacuumCost R (v-A.V u b v) (w-A.V u b w) ≤ ε) :
    (T.μ v).real (thinBand E) / E^2 ≤
      vacuumCost R v w * d + 2*ε + 128*(T.μ v).real (coneStrip (2*E^2))/(δ*d)^2 := by
  letI := T.finite v
  have hc : thinBand E ⊆ lowBand E d ∪ highBand E d := by
    intro p hp
    rcases lt_or_ge p.1 d with h'|h'
    · exact Or.inl ⟨hp,h'⟩
    · exact Or.inr ⟨hp,h'⟩
  have hr := (measureReal_mono (μ := T.μ v) hc).trans (measureReal_union_le _ _)
  have hl := band_density A.locality (lowBand_measurable E d) Set.inter_subset_left he hd
    (fun _ hp => le_of_lt hp.2)
  refine (div_le_div_of_nonneg_right hr (sq_nonneg _)).trans ?_
  rw [add_div,add_assoc]
  exact add_le_add ((div_le_iff₀ (by positivity)).mpr hl) (A.high he he' hd ha hδ h)

end XuGap
