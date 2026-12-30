import WrdClaim
import TchEnd
import FdLetterEnd

/-!
# Field construction from the same ordered functional on both sides of the reflection plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
namespace CommonFields
variable {T : Theory}

theorem probes : ProbeClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,j,C,hc,hp,u⟩ := contact R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,j,C,hc,hp,?_⟩
  intro a
  obtain ⟨Ω,w,y,e⟩ := u a
  refine ⟨Ω,w,y,?_⟩
  intro d T G
  obtain ⟨E,m,l,c,p,_,q⟩ := e d
  refine ⟨E,m,l,c,p,?_⟩
  intro Z h f b x n
  have herm : ∀ j i, conj (OsReflection.kernel R D.four i j) = OsReflection.kernel R D.four j i := by
    intro i j
    rw [← s.2.1,← s.2.1,inner_conj_symm]
  obtain ⟨o,a'⟩ := letter_tests M D.four (along M) z t.invariant herm (fun _ _ => rfl) Z h f b
  exact q _ n x o a'

#print axioms CommonFields.probes
end CommonFields
