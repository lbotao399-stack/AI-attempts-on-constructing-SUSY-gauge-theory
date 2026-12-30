import HotClaim

/-!
# Scalar star and movement on the same words for any reconstructed field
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

variable {L : Type} {R : Alphabet L} {h : List L → ℂ}
  {Q : ℝ → T.H →L[ℂ] T.H} {A : Word R → T.H}

theorem sufficient (z : Consequences T R h Q A) (E : Word R → T.U.smooth)
    (e : ∀ w, (E w : T.H) = A w) (b : Bound T) (s : Adjoints T) (m : SectorValue.Translations T) :
    Final T R h Q A E := by
  obtain ⟨_,_,_,_,_,_,E',e',_,_,j⟩ := z
  have f : E' = E := funext fun i => Subtype.ext ((e' i).trans (e i).symm)
  subst E'
  intro u
  refine j u b (fun V f g _ a i k => s V f g a (E i) (E k)) ?_
  intro V y f g _ a i k
  rw [m V y f g a]

#print axioms CommonFields.sufficient
end CommonFields
