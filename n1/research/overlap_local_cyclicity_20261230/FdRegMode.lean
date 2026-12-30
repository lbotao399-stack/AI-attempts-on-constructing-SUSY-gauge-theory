import FdRegClaim
import ToVTTensor

/-!
# The target density and the ordinary product tests, with literal conjugation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {a b : I} {K : I → I → ℂ} {E : I → T.H}
variable {g p q : (Fin n → E4) → ℂ} {X W : Set (Fin n → E4)}
variable {Z : ((Fin n → E4) × (Fin n → E4)) → ℂ} {u : (Fin n → Test) → I}

open OSInsertion

theorem mode_weight (h : RegularPair K b g u W Z) (atst : WordMode W u b g p a) :
    Continuous p ∧ Function.support p ⊆ W := by
  rcases atst with ⟨-,rfl⟩ | ⟨f,j,-,rfl⟩
  · exact ⟨h.weight,(subset_tsupport _).trans (h.inside.trans interior_subset)⟩
  have k := tensor_bump j
  exact ⟨Complex.continuous_ofReal.comp k.cont,fun x hx => k.supp
    (show tensor f x ≠ 0 from fun l => hx (by simp [boxProfile,l]))⟩

theorem box_mode {f : Fin n → Test} (j : Ordinary W f) :
    WordMode W u b g (boxProfile f) (u f) :=
  Or.inr ⟨f,j,rfl,rfl⟩

theorem box_means {f h : Fin n → Test} :
    reflectedMean Z (boxProfile f) (boxProfile h) =
      OSInsertion.average (fun t => tensor f t.1 * tensor h t.2) Z := by
  unfold reflectedMean OSInsertion.average
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [boxProfile,Complex.conj_ofReal,Complex.real_smul,Complex.ofReal_mul]

theorem box_mean {f : Fin n → Test} (v : (Fin n → E4) → ℂ) :
    (∫ x, boxProfile f x * v x) = OSInsertion.average (tensor f) v := by
  simp only [OSInsertion.average,Complex.real_smul,boxProfile]

#print axioms FieldReconstruction.mode_weight
#print axioms FieldReconstruction.box_mode
#print axioms FieldReconstruction.box_means
#print axioms FieldReconstruction.box_mean
end FieldReconstruction
