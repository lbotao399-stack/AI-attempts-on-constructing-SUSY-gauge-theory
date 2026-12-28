import XuGap.EuclideanSmear

/-!
# Discrete Euclidean spectator words are total

The only cyclicity used is the original one for arbitrary finite
products of compactly smeared physical fields on the common domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H Λ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)

theorem ContinuumSector.word_mem_euclidean (l : List (Z.fields.fields univ)) :
    (Z.fields.word l : H) ∈ Z.euclideanHull := by
  induction l with
  | nil => exact Z.empty_mem
  | cons A l h =>
    obtain ⟨i,f,hf,_,e⟩ := A.property
    rw [ContinuumFields.word,e]
    exact Z.euclidean_smear i f hf h

theorem ContinuumSector.euclidean_total :
    Dense (Submodule.span ℂ (range Z.euclideanWord) : Set H) := by
  apply Dense.of_closure
  apply (Z.fields.cyclic_hilbert Z.cyclic).mono
  change Z.fields.generated.map J.resolution.smooth.subtype ≤ Z.euclideanHull
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact Z.word_mem_euclidean l

#print axioms XuGap.ContinuumSector.word_mem_euclidean
#print axioms XuGap.ContinuumSector.euclidean_total

end XuGap
