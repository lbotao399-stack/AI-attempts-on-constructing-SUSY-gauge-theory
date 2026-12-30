import SpcLabels
import SpcOrbit

/-! Countable approximants for all energy orders, and norm separability at order zero. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap InnerProductSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable

theorem words_of_tests (tests : TestsClaim) : WordsClaim := by
  intro T b finite exhaust
  obtain ⟨s,hs,g⟩ := labels finite exhaust
  obtain ⟨_,d,hd,c,h⟩ := tests
  exact ⟨s,d,hs,hd,g,c,fun k => ⟨vectors_countable hs hd k,local_orbit b g h k⟩⟩

theorem total_of_words (words : WordsClaim) : TotalClaim := by
  intro T total b finite exhaust
  obtain ⟨s,d,_,_,_,_,p⟩ := words b finite exhaust
  have dense : Dense (Submodule.span ℂ (vectors T s d 0) : Set T.H) := by
    intro y
    refine closure_minimal ?_ isClosed_closure (total y)
    rintro _ ⟨v,hv,rfl⟩
    have e := (p 0).2 v hv
    rw [PoincareRep.energy,pow_zero,Module.End.one_apply] at e
    exact e
  exact dense.isSeparable_iff.mp (p 0).1.isSeparable.span

#print axioms SectorSeparable.words_of_tests
#print axioms SectorSeparable.total_of_words
end SectorSeparable
