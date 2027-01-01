import ColumnTwist.Cover
import ColumnTwist.Source

/-! An integral of the finite-mode product law. The same bare representative works at every level. Integrability is only needed to interpret a nonzero integral as physical data. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace ColumnTwist

open MeasureTheory
variable {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) (S : Ω → Stencil Q)

theorem averaged_gauge {B : Ω → Letter → Letter → ℂ}
    (c : ∀ᵐ t ∂μ, covariance (S t) = copies (B t)) :
    Invariant (averaged μ S) := by
  rw [cover_copies μ S c]
  exact invariant_copies _

theorem simultaneous :
    ∃ J, WeightTurn.Lift J ∧
      ∀ (μ : Measure Ω) (S : Ω → Stencil Q),
        let W := field (averaged μ S) J
        Injective W ∧
        (∀ V, W (lQuarter V) = rawQuarter (W V)) ∧
        (∀ d (V : Label), V ∈ Label.dim d →
          ∀ m, d < m+6 → WeightTurn.piece m (W V) = J (WeightTurn.part m V)) ∧
        (∀ B : Ω → Letter → Letter → ℂ, (∀ᵐ t ∂μ, covariance (S t) = copies (B t)) →
          ∀ d V, V ∈ Label.dim d → W V ∈ polyDim d) := by
  obtain ⟨J,s⟩ := WeightTurn.exists_lift
  refine ⟨J,s,?_⟩
  intro ν A
  exact ⟨label_faithful (cover_parity ν A) s,label_turn (cover_balance ν A) s,
    fun _ _ v _ e => label_upper _ s v e, fun _ c _ _ v =>
      label_gauge (cover_parity ν A) (averaged_gauge ν A c) s v⟩

end ColumnTwist

#print axioms ColumnTwist.averaged_gauge
#print axioms ColumnTwist.simultaneous
