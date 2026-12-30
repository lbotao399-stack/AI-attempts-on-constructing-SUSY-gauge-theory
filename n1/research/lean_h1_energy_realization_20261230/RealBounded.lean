import RealPiece

/-!
# Bounded density on a smaller piece of positive mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

variable {ν μ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]

theorem bounded_part {s : Set ℝ} (m : MeasurableSet s)
    (p : ν s ≠ 0) (a : ν.restrict s ≪ μ) :
    ∃ t ⊆ s, MeasurableSet t ∧ ν t ≠ 0 ∧
      ∃ (f : ℝ → ℝ≥0∞) (n : ℕ), Measurable f ∧ (∀ r, f r ≤ n) ∧
        μ.withDensity f = ν.restrict t := by
  let g := (ν.restrict s).rnDeriv μ
  have b : Measurable g := Measure.measurable_rnDeriv _ _
  let u := fun n : ℕ => s ∩ {r | g r ≤ (n : ℝ≥0∞)}
  have n0 : ∃ n, ν (u n) ≠ 0 := by
    by_contra! e
    have z : ν (⋃ n, u n) = 0 := measure_iUnion_null e
    have h : ∀ᵐ r ∂ν.restrict s, g r < ∞ := a.ae_le (Measure.rnDeriv_lt_top (ν.restrict s) μ)
    have j : ∀ᵐ r ∂ν.restrict s, r ∉ ⋃ n, u n :=
      ae_restrict_of_ae (measure_zero_iff_ae_nmem.mp z)
    have q : ∀ᵐ r ∂ν.restrict s, r ∉ s := by
      filter_upwards [h,j] with r hr hj tr
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hr.ne
      exact hj (mem_iUnion.mpr ⟨n,tr,hn.le⟩)
    have l := measure_zero_iff_ae_nmem.mpr q
    rw [Measure.restrict_apply m,inter_self] at l
    exact p l
  obtain ⟨n,hn⟩ := n0
  have t : MeasurableSet (u n) := m.inter (measurableSet_le b measurable_const)
  refine ⟨u n,inter_subset_left,t,hn,(u n).indicator g,n,b.indicator t,?_,?_⟩
  · intro r
    by_cases e : r ∈ u n
    · rw [indicator_of_mem e]
      exact e.2
    · rw [indicator_of_not_mem e]
      exact zero_le _
  · rw [withDensity_indicator t,← restrict_withDensity t, show μ.withDensity g = ν.restrict s
        from Measure.withDensity_rnDeriv_eq _ _ a, Measure.restrict_restrict_of_subset inter_subset_left]

#print axioms GoT.Realization.bounded_part
end GoT.Realization
