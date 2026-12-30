import SrcClaim
import FdBasicEnd
import CteEnd

/-!
# Build the unique smeared field before testing the scalar insertion columns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction
namespace CommonFields
variable {T : Theory}

theorem realize : RealizeClaim := by
  intro L R h H _ _ _ V Ω Q A c d T
  have z : Consequences T R h Q A := c (supply d 0)
  obtain ⟨_,_,s,_,_,_,E,j,l,a,_⟩ := z
  refine ⟨E,j,l,a,fun K b t g m => ?_⟩
  obtain ⟨F,⟨e,y,u,v,q,r,o⟩,uniq⟩ := kernel_basic E K s l a b t g m
  let S := withField T F
  refine ⟨F,⟨e,y,u,v,q,r,o,?_⟩,?_⟩
  · have p : Consequences S R h Q A := c (supply d F)
    obtain ⟨_,_,_,_,_,_,E',j',_,_,z⟩ := p
    have eq : E' = E := funext fun w => Subtype.ext ((j' w).trans (j w).symm)
    subst E'
    intro h₀
    obtain ⟨e₀,e₁⟩ := entries l e
    obtain ⟨em,el,ep⟩ := e₁ u
    obtain ⟨t₀,t₁⟩ := z h₀ y (e₀.mp g) (em.mp m)
    exact ⟨t₀,fun a b => t₁ (el.mp a) (ep.mp b)⟩
  · rintro G ⟨w,x,p,d',k,u',g',_⟩
    exact uniq G ⟨w,x,p,d',k,u',g'⟩

theorem ordered : OrderedClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,_,_,b⟩ := CommonTime.build R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,fun a => ?_⟩
  obtain ⟨Ω,w,y,h⟩ := b a
  exact ⟨Ω,w,y,realize D.four Ω _ (vector S) h⟩

#print axioms CommonFields.realize
#print axioms CommonFields.ordered
end CommonFields
