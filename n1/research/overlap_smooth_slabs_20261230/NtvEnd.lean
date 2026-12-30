import NtvClaim
import TenEnd
import VryFixed
import FdChartEnd
import ToVLEnd

/-!
# Local polynomial totality and the five vacuum laws for variable smooth profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open RotationFamily GapWords MovingSlabs
namespace CommonFields
variable {T : Theory}

theorem from_density : SourceFieldClaim := by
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
  obtain ⟨E,m,l,c,_,q⟩ := e d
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
  intro P₀ A₀ m₀ F₀ er rt sch den cov ψ pr Z ch
  obtain ⟨simple,e',f,b⟩ := frame F₀ pr
  have x := contact_linear t.invariant den pr
  have bulk := GapWords.bulk A₀ D.four (ungrade den)
  have gram : SlabCoefficients.Gram E G := by
    intro j i
    rw [m,m]
    exact s.2.1 _ _
  have cover := chart_cover (T := T) A₀ D.four (fun w => (E w : T.H)) rt
    (chart_phase A₀ D.four F₀.rows sch) gram cov
  have n := controlled B C E G (word_dense B c) t₁ (retreat_words M C hc) gram _ ch
  obtain ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,_,A,⟨h₁,h₂,F,p₁,_⟩,_⟩,_⟩ := q Z e' f b x n
  refine ⟨J,⟨r₁,r₂,r₃,r₄,r₅,l₀,A,⟨h₁,h₂,F,⟨p₁,loss y c l₀ h₁ h₂ p₁,?_⟩,
    fun _ h => plane_field_unique h.1 p₁⟩,fun _ h => WordEstimate.unique c h.1 h₁ h.2.1 h₂⟩,
    fun _ h => contact_unique h.1 r₁⟩
  have o := GapWords.single A₀ C D.four Z J hc k.ordered t.invariant r₁ er simple bulk
  have totals := gap_cover B C D.four (GapWords.basic A₀) S s J₀ E J A F m c t₁ h₁ h₂ vac p₁
    w.symm o cover
  exact recover E y vac unit a₀ l p₁ totals

#print axioms CommonFields.from_density
end CommonFields
