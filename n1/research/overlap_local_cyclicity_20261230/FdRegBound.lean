import FdRegMode
import FdConeTests

/-!
# Diagonal control for normalized products, independent of time gaps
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

theorem smaller_ordinary (k : X ⊆ W) {f : Fin n → Test} (o : OSInsertion.Ordinary X f) :
    OSInsertion.Ordinary W f := ⟨o.1,o.2.trans k⟩

theorem smaller_weight {f : Fin n → Test} (o : OSInsertion.Ordinary X f) :
    Function.support (boxProfile f) ⊆ X := by
  intro x hx
  exact o.2 (show OSInsertion.tensor f x ≠ 0 from fun h => hx (by simp [boxProfile,h]))

theorem mode_diagonal (d : RegularPair K b g u W Z) :
    ∃ M : ℝ, ∀ f, OSInsertion.Ordinary W f → √(K (u f) (u f)).re ≤ M := by
  obtain ⟨M,m⟩ := (d.compact.prod d.compact).exists_bound_of_continuousOn d.pair
  refine ⟨√M,fun f o => ?_⟩
  apply Real.sqrt_le_sqrt
  refine (Complex.re_le_norm _).trans ?_
  rw [d.value _ _ _ _ (box_mode o) (box_mode o),box_means]
  exact cone_pair_bound d.compact (doubled_box o) d.pair m

#print axioms FieldReconstruction.smaller_ordinary
#print axioms FieldReconstruction.smaller_weight
#print axioms FieldReconstruction.mode_diagonal
end FieldReconstruction
