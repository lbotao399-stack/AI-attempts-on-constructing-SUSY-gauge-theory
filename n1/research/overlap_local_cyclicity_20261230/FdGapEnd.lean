import FdGapCover
import FdGapFinite
import FdTraceEnd
import FdOsEnd

/-!
# The unique spacetime field is cyclic on the reflection Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction


theorem gap_build : GapBuildClaim := by
  intro T L R B M C h U S k s
  letI := S.normed
  letI := S.inner
  intro P Y p j hv a σ cover
  obtain ⟨E,e,-,c⟩ := (os_core B M C S k s P Y p j).2.2.2
  have t : ShiftedWords B C E := by
    intro u hu w
    rw [e,e,← j u hu,p]
  refine ⟨E,e,c,t,?_⟩
  intro J b star move kJ
  obtain ⟨A,⟨r,d,⟨F,z,u⟩⟩,v⟩ := spatial_field E J σ c b star move
  have total := gap_cover B C h U S k Y E J A F e c t r d a z hv kJ cover
  refine ⟨A,⟨r,d,⟨F,⟨z,total⟩,fun G y => u G y.1⟩⟩,?_⟩
  rintro Z ⟨rZ,dZ,⟨G,⟨zG,-⟩,uG⟩⟩
  exact v Z ⟨rZ,dZ,⟨G,zG,fun H w => uG H
    ⟨w,gap_cover B C h U S k Y E J Z H e c t rZ dZ a w hv kJ cover⟩⟩⟩

#print axioms FieldReconstruction.gap_build
end FieldReconstruction
