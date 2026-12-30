import RealMaximal

/-!
# Packing positive pieces until their complement is null
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem packing (P : Set ℝ → Prop)
    (w : ∀ s, MeasurableSet s → ν s ≠ 0 →
      ∃ t ⊆ s, MeasurableSet t ∧ ν t ≠ 0 ∧ P t) :
    ∃ (F : Set (Set ℝ)), Countable F ∧ (∀ i : F, MeasurableSet i.val) ∧
      (∀ ⦃i j : F⦄, i ≠ j → Disjoint i.val j.val) ∧ ν (⋃ i : F, i.val)ᶜ = 0 ∧
      ∀ i : F, P i.val := by
  obtain ⟨F,g,d,l⟩ := maximal (fun t => MeasurableSet t ∧ ν t ≠ 0 ∧ P t)
  haveI : Countable F := small_family (ν := ν)
    (fun s a => ⟨(g s a).1, pos_iff_ne_zero.mpr (g s a).2.1⟩) d
  have m (i : F) := (g i i.2).1
  refine ⟨F,inferInstance,m,fun i j e => d i.2 j.2 (fun u => e (Subtype.ext u)),?_,
    fun i => (g i i.2).2.2⟩
  by_contra h
  obtain ⟨t,r,a,b,o⟩ := w _ (MeasurableSet.iUnion m).compl h
  have y : ∀ u ∈ F, Disjoint t u := by
    intro u hu
    exact disjoint_left.mpr fun x hx z => r hx (mem_iUnion.mpr ⟨⟨u,hu⟩,z⟩)
  have q := l t ⟨a,b,o⟩ y
  exact b (by rw [show t = ∅ from disjoint_self.mp (y t q),measure_empty])

#print axioms GoT.Realization.packing
end GoT.Realization
