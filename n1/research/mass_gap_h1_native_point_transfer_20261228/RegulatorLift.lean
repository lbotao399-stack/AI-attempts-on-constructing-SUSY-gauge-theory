import D4Bridge.RegulatorSupport

/-! Compact images suffice to return a full-measure existence statement to the original coupling. No measurable choice of a fine sequence is asserted. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]

theorem lift_observation {p : X → Y} (hp : Continuous p) {h : Ω → Y} (mh : Measurable h)
    (hmap : ν.map p = μ.map h) {P : X → Prop} (good : ∀ᵐ z ∂ν, P z) :
    ∀ᵐ x ∂μ, ∃ z, p z = h x ∧ P z := by
  rw [ae_iff] at good ⊢
  obtain ⟨B,sub,mb,zero⟩ := exists_measurable_superset_of_null good
  by_contra e
  obtain ⟨K,hK,closed,small⟩ := mb.compl.exists_isCompact_diff_lt (measure_ne_top ν _) e
  have r : MeasurableSet (p '' K)ᶜ := (closed.image hp).measurableSet.compl
  have bad : {x | ¬ ∃ z, p z = h x ∧ P z} ⊆ h ⁻¹' (p '' K)ᶜ := by
    rintro x hx ⟨z,hz,hzx⟩
    exact hx ⟨z,hzx,Classical.byContradiction fun hn => hK hz (sub hn)⟩
  have lo := measure_mono (μ := μ) bad
  rw [← Measure.map_apply mh r, ← hmap,Measure.map_apply hp.measurable r,
    ← measure_diff_null (s := p ⁻¹' _) zero] at lo
  apply (not_le.mpr small)
  refine lo.trans (measure_mono ?_)
  exact fun z hz => ⟨hz.2,fun hk => hz.1 ⟨z,hk,rfl⟩⟩

#print axioms XuGap.NativeSchwartz.lift_observation
end XuGap.NativeSchwartz
