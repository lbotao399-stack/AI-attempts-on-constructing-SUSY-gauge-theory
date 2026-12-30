import EbDAtomic
import EbDRealize
import FdOsEnd

/-! Construct a unique scalar form and its unique smooth field from finite
matrix estimates and a positive-time difference on individual words. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
namespace WordShift

theorem operators : OperatorClaim := by
  intro T B I C E K s d g p a
  refine realize B s ?_ p (atomic_time B C E K g a)
  rw [← lift_span E (fun i => (E i : T.H)) (fun _ => rfl)]
  refine (span_core B _ d ?_).2
  intro t h i
  have e := g ⟨t,h.le⟩ h i
  change B.read (heat t) (E i) = _ at e
  rw [e]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem reflected : ReflectedClaim := by
  intro T B L R M C S h s a c
  letI := S.normed
  letI := S.inner
  intro P J v j
  obtain ⟨E,e,_,d⟩ := (os_core B M C S a c P J v j).2.2.2
  have g : ShiftedWords B C E := by
    intro t ht i
    rw [e,e,← j t ht,v]
  exact ⟨E,e,fun K p u => realize B s d p (atomic_time B C E K g u)⟩

#print axioms WordShift.operators
#print axioms WordShift.reflected
end WordShift
