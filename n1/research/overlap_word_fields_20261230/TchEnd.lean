import TchClaim
import HotEnd
import FdContactEnd
import EbPEnd
import RchEnd

/-!
# From the ordered functional to fields via the actual spatial and thermal word translations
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

theorem contact : ContactBuildClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,C,hc,hp,u⟩ := from_heat R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,?_,C,hc,hp,?_⟩
  · intro k
    obtain ⟨W,h⟩ := OsReflection.spin s r k
    refine ⟨W,h,?_,fun c q => (cone r c q).2.1,?_⟩
    · intro _ _ μ _ n
      exact cone_finite μ s r h n
    intro c r' b
    obtain ⟨V,i,j⟩ := ConeRotation.boost s r b
    exact ⟨V,⟨i,RotationFamily.analytic i⟩,fun _ a => j _ a.1⟩
  intro a
  obtain ⟨Ω,w,y,e⟩ := u a
  refine ⟨Ω,w,y,?_⟩
  intro d T G
  obtain ⟨E,m,l,c,⟨B,q⟩,p,_⟩ := e d
  have h : SlabCoefficients.Gram E G := by
    intro j i
    rw [m,m]
    exact s.2.1 _ _
  refine ⟨E,m,l,c,p,fun K => SlabDensity.bound B C E G K y q h (retreat_words M C hc),?_⟩
  obtain ⟨E',e',_,o⟩ := contact_field (T := T) B M (along M) C S y s hc
    (LinearIsometryEquiv.refl ℂ S.H) (fun t ht i => by
      have j := q t ht i
      rw [m,m] at j
      exact j) (fun x w => space_along r x w)
  have eq : E' = E := funext fun i => Subtype.ext ((e' i).trans (m i).symm)
  subst E'
  exact o

#print axioms CommonFields.contact
end CommonFields
