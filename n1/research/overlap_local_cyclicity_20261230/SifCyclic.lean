import SifRecover
import FdLayerEnd

/-!
# All five seed conditions from the two probe rates and ordered scalar columns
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

theorem cyclic_fields : CyclicClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,j,C,hc,hp,u⟩ := rates R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,j,C,hc,hp,?_⟩
  intro a
  obtain ⟨Ω,w,y,e⟩ := u a
  refine ⟨Ω,w,y,?_⟩
  intro d T G
  obtain ⟨E,m,l,c,_,q⟩ := e d
  let J₀ : S.H ≃ₗᵢ[ℂ] T.H := LinearIsometryEquiv.refl ℂ S.H
  obtain ⟨a₀,_,B,_,i⟩ := CommonTime.transfer (T := T) r.1 J₀ (fun _ _ => rfl)
  have t : ShiftedWords B C E := by
    intro t _ w
    rw [m,m]
    exact (i t (vector S w)).symm.trans (congrArg J₀ (hp t w))
  have h : SlabCoefficients.Gram E G := by
    intro j i
    rw [m,m]
    exact s.2.1 _ _
  have vac : ∀ x, T.U.trans x T.Ω = T.Ω := by
    intro x
    change U x (Ω : S.H) = (Ω : S.H)
    rw [w,r.2.1]
  have unit : ‖(T.Ω : T.H)‖ = 1 := by
    change ‖(Ω : S.H)‖ = 1
    rw [w,v.1]
  have e0 : (E (empty R) : T.H) = T.Ω := (m _).trans w.symm
  refine ⟨E,m,l,c,?_⟩
  intro Z e' f b x n
  obtain ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,_⟩,_⟩,_⟩,_⟩ := q Z e' f b x n
  refine ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,loss y c l₀ h₁ h₂ p₁,?_⟩,
    fun _ h => plane_field_unique h.1 p₁⟩,fun _ h => WordEstimate.unique c h.1 h₁ h.2.1 h₂⟩,
    fun _ h => contact_unique h.1 r₁⟩
  intro D' d' col
  have z' := (plane_trace c h₁ h₂).mp (trace_zero J)
  have totals := ordered_total B C E G J A F c t h h₁ z' h₂ vac p₁ (empty R) D' e0 d' col
  exact recover E y vac unit a₀ l p₁ totals

#print axioms CommonFields.cyclic_fields
end CommonFields
