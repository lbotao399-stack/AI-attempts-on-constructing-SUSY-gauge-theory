import ToVKSpace
import ToVKSlice
import ToVJEnd

/-! The canonical four-dimensional insertion formula is sufficient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem bulk : SliceClaim := by
  intro T L P R M A h a p τ j i u
  obtain ⟨ρ,c,hρ⟩ := a p τ j i u
  obtain ⟨d,e⟩ := fibres c
  refine ⟨d,slice_cont c e,?_⟩
  intro f k q
  have s := in_support q
  obtain ⟨l,r⟩ := disintegrate _ (available k s c)
  dsimp only
  rw [sliced e f k q]
  exact ⟨l,(hρ f k s).trans r⟩

theorem density : DensityClaim := by
  intro T L P R M A C h D J m o z r e q b
  exact single A C h D J m o z r e q (bulk A h b)

#print axioms GapWords.bulk
#print axioms GapWords.density
end GapWords
