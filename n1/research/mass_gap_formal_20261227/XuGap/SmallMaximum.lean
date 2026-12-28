import XuGap.SmallField

/-!
# Xu (7.3). One energy works for every component
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} [Fintype ι] [Nonempty ι] {D : ι → ℝ → H →L[ℂ] H}

theorem magnitude_strict (h : ∀ i, Tendsto (fun E => ‖D i E‖ / E^5) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E => magnitude D E / E^5) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [low_energy] with E he
    exact ha.trans_le (div_nonneg (magnitude_nonneg _ _) (pow_nonneg he.1.le _))
  intro a ha
  have k : ∀ᶠ E in 𝓝[>] 0, ∀ i, ‖D i E‖ / E^5 < a :=
    eventually_all.mpr (fun i => (h i).eventually (gt_mem_nhds ha))
  filter_upwards [low_energy,k] with E he hb
  have hp : 0 < E^5 := pow_pos he.1 _
  exact (div_lt_iff₀ hp).mpr ((Finset.sup'_lt_iff _).mpr fun i _ =>
    (div_lt_iff₀ hp).mp (hb i))

theorem magnitude_start (h : Tendsto (fun E => magnitude D E / E^5) (𝓝[>] 0) (𝓝 0))
    {e₀ : ℝ} (he : 0 < e₀) :
    ∀ δ : ℝ, 0 < δ → ∃ e, 0 < e ∧ e ≤ e₀ ∧ magnitude D e ≤ δ * e^5 := by
  intro δ hd
  obtain ⟨e,hp,hu,hb⟩ := (show ∀ᶠ e in 𝓝[>] 0,
      0 < e ∧ e < e₀ ∧ magnitude D e / e^5 < δ from by
    filter_upwards [low_energy,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he),
      h.eventually (gt_mem_nhds hd)] with e hp hu hb
    exact ⟨hp.1,hu,hb⟩).exists
  exact ⟨e,hp,hu.le,((div_lt_iff₀ (pow_pos hp 5)).mp hb).le⟩

#print axioms XuGap.magnitude_strict
#print axioms XuGap.magnitude_start

end XuGap
