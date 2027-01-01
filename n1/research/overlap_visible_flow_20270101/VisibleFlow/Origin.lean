import VisibleFlow.Route
import LevelFlow.Supply

/-! The only transfer tested at the start acts on the Wick field of a pure input. It suffices to use the fixed finite list before either limit. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
namespace VisibleFlow

variable {d : ℕ} (A : Start d)

def origin : Label →ₗ[ℂ] Raw :=
  ColumnTwist.field (ColumnTwist.averaged A.law A.stencil) A.lift

theorem origin_turn (h : WeightTurn.Lift A.lift) (v : Label) :
    origin A (lQuarter v) = rawQuarter (origin A v) :=
  ColumnTwist.label_turn (ColumnTwist.cover_balance A.law A.stencil) h v

def test (v : Label) :=
  Pass A.level.tests rawQuarter (A.transfer d) d (origin A v)

def Ready : Prop :=
  visible A.level quarter ∧ WeightTurn.Lift A.lift ∧ ∀ k, test A (roster d k)

theorem enough :
    (∀ k, test A (roster d k)) ↔ ∀ v, WeightTurn.PureWeight d v → test A v := by
  let T := A.level.tests
  let U : Raw →ₗ[ℂ] Responses A.level.X := T.act.comp (A.transfer d)
  let W : Raw →ₗ[ℂ] Responses A.level.X := (A.transfer d).comp (rawQuarter : Module.End ℂ Raw)
  let f : Label →ₗ[ℂ] Inputs Field true d := (readings T.read true d).comp (U.comp (origin A))
  let g : Label →ₗ[ℂ] Inputs Field true d := (readings T.read true d).comp (W.comp (origin A))
  let M := LinearMap.eqLocus f g
  have h : ∀ v, test A v ↔ v ∈ M := fun _ => Iff.rfl
  constructor
  · intro g v p
    have u : Space d ≤ M := by
      rw [← exact_span,Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      exact (h _).mp (g k)
    exact (h _).mpr (u ((pure_iff d v).mp p))
  · exact fun g k => g _ (roster_pure d k)

theorem of_regular (h : A.regular) : Ready A := by
  refine ⟨old A.level h.1,h.2.1,?_⟩
  intro k
  by_cases p : 0 < d
  · exact congrArg (readings A.level.tests.read true d) (h.2.2 d p le_rfl _).symm
  · unfold test Pass Seen
    funext i
    exact False.elim (p ((valid i).1.trans_le (level_le i)))

end VisibleFlow

#print axioms VisibleFlow.origin_turn
#print axioms VisibleFlow.enough
#print axioms VisibleFlow.of_regular
