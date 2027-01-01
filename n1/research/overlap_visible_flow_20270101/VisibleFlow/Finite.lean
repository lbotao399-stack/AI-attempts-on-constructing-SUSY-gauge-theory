import VisibleFlow.Identified
import VisibleFlow.Bare

/-! For each layer use the same fixed homogeneous basis as for the exterior comparison. A probe space itself is allowed to be infinite. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
namespace VisibleFlow

variable {d : ℕ} (A : Start d)

def sampleTest {Y X : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    (T : Tests X Field) (F : Y →ₗ[ℂ] Responses X) (d : ℕ) (v w : Y) : Prop :=
  ∀ a α l, retain true d (T.orders a) α l →
    T.sample a (F w α) l = phase l * T.sample a (F v α) l

def layerTest (S : Layer Field d) :=
  S.tests.spin = quarter ∧
  ∀ n, 0 < n → n ≤ d → ∀ k,
    let v := Module.finBasis ℂ (Field n) k
    sampleTest S.tests (S.incoming n) d v (quarter n v)

theorem layer_iff (S : Layer Field d) : layerTest S ↔ visible S quarter := by
  refine and_congr_right fun e => ?_
  constructor
  · intro h n p a
    refine pass_span _ _ _ (Module.finBasis ℂ (Field n)).span_eq ?_
    rintro _ ⟨k,rfl⟩
    rw [e,bare_pass]
    exact h _ p a k
  · intro s n p a k
    have u := s n p a (Module.finBasis ℂ (Field n) k)
    rw [e,bare_pass] at u
    exact u

def startTest :=
  layerTest A.level ∧ WeightTurn.Lift A.lift ∧ ∀ k,
    let v := origin A (roster d k)
    sampleTest A.level.tests (A.transfer d) d v (rawQuarter v)

theorem start_iff : startTest A ↔ Ready A := by
  rw [startTest,Ready,layer_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => by
      dsimp only
      rw [rotation_at]
      exact (bare_pass A.level.tests (rawQuarter : Module.End ℂ Raw) (A.transfer d)
        (d := d) (origin A (roster d k))).symm

def chartTest (C : Chart d) :=
  startTest C.initial ∧ (∀ S ∈ C.route, layerTest S) ∧ WeightTurn.Lift C.stamp

theorem chart_iff (C : Chart d) : chartTest C ↔ Works C := by
  simp only [chartTest,start_iff,Works,Admissible,layer_iff]

end VisibleFlow

#print axioms VisibleFlow.layer_iff
#print axioms VisibleFlow.start_iff
#print axioms VisibleFlow.chart_iff
