import TenClaim
import FdRegEnd
import SifCyclic
import ToVJEnd
import FdGapEnd
import ToVWEnd
import EbGEnd

/-!
# The local polynomials are total on the actual reflection quotient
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

theorem tensor_fields : TensorClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,j,C,hc,hp,u⟩ := cyclic_fields R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,j,C,hc,hp,?_⟩
  intro a
  obtain ⟨Ω,w,y,e⟩ := u a
  refine ⟨Ω,w,y,?_⟩
  intro d T G
  obtain ⟨E,m,l,c,q⟩ := e d
  let J₀ : S.H ≃ₗᵢ[ℂ] T.H := LinearIsometryEquiv.refl ℂ S.H
  obtain ⟨a₀,_,B,_,i⟩ := CommonTime.transfer (T := T) r.1 J₀ (fun _ _ => rfl)
  have t₁ : ShiftedWords B C E := by
    intro t _ w
    rw [m,m]
    exact (i t (vector S w)).symm.trans (congrArg J₀ (hp t w))
  have vac : ∀ x, T.U.trans x T.Ω = T.Ω := by
    intro x
    change U x (Ω : S.H) = (Ω : S.H)
    rw [w,r.2.1]
  have unit : ‖(T.Ω : T.H)‖ = 1 := by
    change ‖(Ω : S.H)‖ = 1
    rw [w,v.1]
  refine ⟨E,m,l,c,?_⟩
  rintro Z e' f b x n ⟨er,P₀,A₀,simple,bulk,cover⟩
  obtain ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,p₂,_⟩,_⟩,_⟩,_⟩ := q Z e' f b x n
  refine ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,p₂,?_⟩,
    fun _ h => plane_field_unique h.1 p₁⟩,fun _ h => WordEstimate.unique c h.1 h₁ h.2.1 h₂⟩,
    fun _ h => contact_unique h.1 r₁⟩
  have o := GapWords.single A₀ C D.four Z J hc k.ordered t.invariant r₁ er simple bulk
  have totals := gap_cover B C D.four (GapWords.basic A₀) S s J₀ E J A F m c t₁ h₁ h₂ vac p₁
    w.symm o cover
  exact recover E y vac unit a₀ l p₁ totals

#print axioms CommonFields.tensor_fields
end CommonFields
