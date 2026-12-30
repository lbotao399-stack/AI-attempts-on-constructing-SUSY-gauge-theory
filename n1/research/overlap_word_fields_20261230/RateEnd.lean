import RateClaim
import WrdEnd
import FdTwoEnd

/-!
# Unique spatial kernel, sharp-time form and smeared field from the ordered probes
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

theorem rates : RatesClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,j,C,hc,hp,u⟩ := probes R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,s,v,g,P,U,r,j,C,hc,hp,?_⟩
  intro a
  obtain ⟨Ω,w,y,e⟩ := u a
  refine ⟨Ω,w,y,?_⟩
  intro d T G
  obtain ⟨E,m,l,c,p,q⟩ := e d
  let J₀ : S.H ≃ₗᵢ[ℂ] T.H := LinearIsometryEquiv.refl ℂ S.H
  obtain ⟨_,_,B,_,i⟩ := CommonTime.transfer (T := T) r.1 J₀ (fun _ _ => rfl)
  have t : ShiftedWords B C E := by
    intro t _ w
    rw [m,m]
    exact (i t (vector S w)).symm.trans (congrArg J₀ (hp t w))
  have h : SlabCoefficients.Gram E G := by
    intro j i
    rw [m,m]
    exact s.2.1 _ _
  have dense : Dense (Submodule.span ℂ (range fun i => (E i : T.H)) : Set T.H) := by
    simp only [m]
    exact s.2.2.2.2
  refine ⟨E,m,l,c,p,?_⟩
  intro Z e' f b x n
  obtain ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,_,A,⟨h₁,h₂,F,p₁,h₃⟩,a₀⟩,_⟩ :=
    q Z e' f b x (probe_bound B C E G dense t (retreat_words M C hc) h _ n)
  refine ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,p F p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟩,
    fun _ y => h₃ _ y.1⟩,?_⟩,fun _ y => contact_unique y.1 r₁⟩
  rintro A' ⟨m',b',F',h',u'⟩
  exact a₀ A' ⟨m',b',F',h'.1,fun _ j => u' _ ⟨j,p _ j.2.1 j.2.2.1 j.2.2.2.1⟩⟩

#print axioms CommonFields.rates
end CommonFields
