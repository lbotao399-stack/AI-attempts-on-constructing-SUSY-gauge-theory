import HotFinal
import SlbRates
import EbDEnd
import SrcEnd
import EbYEnd
import FdPlaneEnd

/-!
# Two field constructions from dyadic positive-word bounds on the reflection space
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

theorem from_heat : HeatClaim := by
  intro L R D k z M t
  obtain ⟨S,s,v,g,P,U,r,_,_,b⟩ := CommonTime.build R D k z M t
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain ⟨C,hc,hp⟩ := CommonTime.shift r
  refine ⟨S,s,v,g,P,U,r,C,hc,hp,fun a => ?_⟩
  obtain ⟨Ω,w,y,h⟩ := b a
  refine ⟨Ω,w,y,?_⟩
  intro d T
  obtain ⟨E,m,l,c,u⟩ := realize D.four Ω _ (vector S) h d
  have z₀ : Consequences T R D.four (fun t => P t.toNNReal) (vector S) := h (supply d 0)
  obtain ⟨_,_,j,_,⟨B,mB⟩,_⟩ := z₀
  have e : ShiftedWords B C E := by
    intro t _ i
    rw [← mB t t.property,m,m]
    simp only [Real.toNNReal_coe]
    exact hp t i
  have finish : ∀ F : OperatorField T, let Z := withField T F
      Bound Z → Adjoints Z → SectorValue.Translations Z →
      Final Z R D.four (fun t => P t.toNNReal) (vector S) E := by
    intro F
    exact sufficient (T := withField T F) (h (supply d F)) E m
  refine ⟨E,m,l,c,⟨B,e⟩,finish,fun K hk => ?_⟩
  have bound := thermal B C E K j e (retreat_words M C hc) hk
  refine ⟨fun p => u K bound (atomic_time B C E K e p),?_⟩
  intro q a' k'
  obtain ⟨A,⟨ma,ba,F,p,o⟩,n⟩ := plane_field E K j c bound q a' k'
  refine ⟨A,⟨ma,ba,F,⟨p,finish F p.2.1 p.2.2.1 p.2.2.2.1⟩,fun G v => o G v.1⟩,?_⟩
  rintro A' ⟨h₁,h₂,F',h₃,h₄⟩
  exact n A' ⟨h₁,h₂,F',h₃.1,fun _ x => h₄ _ ⟨x,finish _ x.2.1 x.2.2.1 x.2.2.2.1⟩⟩

#print axioms CommonFields.from_heat
end CommonFields
