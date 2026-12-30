import SifClaim
import RateEnd
import FdMassEnd

/-!
# Energy loss and graph density for the field obtained from the common reconstruction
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

theorem recover {I : Type} (E : I → T.U.smooth) {Q : ℝ → T.H →L[ℂ] T.H}
    {A : InsertionEstimate.MatrixForm T} {F : OperatorField T}
    (s : T.U.SpectrumIn forwardCone) (v : ∀ x, T.U.trans x T.Ω = T.Ω)
    (n : ‖(T.Ω : T.H)‖ = 1) (a : EuclideanEnergy.Continuation T Q)
    (g : LocalCore.Total T.U (Submodule.span ℂ (range E))) (p : PlaneField E A F)
    (t : LocalCore.Total T.U (withField T F).localVectors) : Recovered (withField T F) Q E := by
  let Z := withField T F
  have b : Bound Z := p.2.1
  have r : LocalCore.Translations Z := ⟨v,p.2.2.2.1⟩
  have h : Seed Z := ⟨s,v,p.2.2.1,p.2.2.2.1,t⟩
  refine ⟨⟨h,p.2.2.2.2.2.1,p.2.2.2.2.2.2,p.2.2.2.2.1,(EuclideanHeat.identify a).2,
    LocalCore.cyclic r t,EuclideanTotal.small r b t⟩,?_⟩
  intro i j
  let W := Submodule.span ℂ (range E)
  have l := FieldReconstruction.lorentz (T := Z) W g b h.field_star
    ((word_lorentz (T := Z) E).mp i)
  have k := FieldReconstruction.graded (T := Z) W g b h.field_star l ((word_local (T := Z) E).mp j)
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := SectorPurity.purity h k n
  exact ⟨l,k,r₁.trans (r₂.trans (r₃.trans (r₄.trans r₅))),SectorSpectrum.spectrum_model h k n⟩

theorem loss {I : Type} {E : I → T.U.smooth} {J : SpatialKernel T I}
    {A : InsertionEstimate.MatrixForm T} {F : OperatorField T}
    (s : T.U.SpectrumIn forwardCone) (c : Core T (Submodule.span ℂ (range E)))
    (p : SpatialBound E J) (a : WordEstimate.Matches E (traceKernel J) A)
    (b : SharpBound A) (q : PlaneField E A F) : Loss T F := by
  intro V
  obtain ⟨j,N,m,C,d,u⟩ := p V
  have y : GridOrder E J V j N m C := u
  refine ⟨j,max N m,C,d,fun k f v => ?_⟩
  rw [two_mul]
  exact precise_order E J A F s c a b q V _ _ _ _ d (common_grid_order s d y) k f v

#print axioms CommonFields.recover
#print axioms CommonFields.loss
end CommonFields
