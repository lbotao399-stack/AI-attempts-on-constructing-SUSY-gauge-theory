import FdSlabOsClaim
import FdSlabGrid
import FdSlabGram
import EbYBack

/-!
# The sharp-time reconstruction on an actual reflection quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory}

theorem slab_os : SlabOsClaim := by
  intro T B L R M P C S h s k c
  letI := S.normed
  letI := S.inner
  intro U timeLaw spaceLaw
  have d := os_dense S k U
  obtain ⟨E,e,_,u⟩ := (thermal_words B M C _ c d timeLaw).2.2.2
  have a : ShiftedWords B C E := by
    intro t i w
    rw [e,e,timeLaw t i w]
  have p : ∀ x : tangent, ∀ i, T.U.trans x (E i) = (E (P x i) : T.H) := by
    intro x i
    rw [e,e,spaceLaw]
  have l := gram_size k U e
  refine ⟨E,e,u,a,l,fun J b j m => ?_⟩
  have q := dyadic_grid B C E J s a (retreat_words M C c) (raw_thermal l b)
  exact ⟨q,trace_estimate q,spatial_field E J s u q j (grid_move p m)⟩

#print axioms FieldReconstruction.slab_os
end FieldReconstruction
