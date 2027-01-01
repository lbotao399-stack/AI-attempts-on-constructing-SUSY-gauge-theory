import LevelFlow.Chart

/-! Matching is tested at any continuation of the route. It suffices to check a pure input, with the profile index still attached. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} (C : Chart d)

def Chart.meets (v : Label) (y : Rows Field Unit d) : Prop :=
  C.initial.matches d v ((asRows d).symm (C.reference ^ 4 • flowing C.route Unit y))

theorem Chart.identify (h : C.good) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) :
    C.meets v y ↔ y = C.coefficients v := by
  rw [Chart.meets,C.initial.unique h.1 le_rfl,LinearEquiv.symm_apply_eq]
  change C.reference ^ 4 • flowing C.route Unit y = _ ↔
    y = atReference C.route C.reference Unit (C.initial.E C.unit (anchor d v))
  rw [C.initial.pure C.unit p,← same_start_iff C.route [] C.ref_ne,List.append_nil,
      (empty _).1]

theorem Chart.recognize (h : C.good) {v : Label} (p : WeightTurn.PureWeight d v) :
    C.meets v (C.coefficients v) := (C.identify h p _).mpr rfl

theorem Chart.continue_iff (h : C.good) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) (W : List (Layer Field d)) :
    C.meets v y ↔
      C.reference ^ 4 • flowing (C.route ++ W) Unit y =
        flowing W Unit (asRows d (C.initial.e d v)) := by
  rw [C.identify h p,same_start_iff _ _ C.ref_ne,← C.initial.pure C.unit p]
  rfl

end LevelFlow

#print axioms LevelFlow.Chart.identify
#print axioms LevelFlow.Chart.recognize
#print axioms LevelFlow.Chart.continue_iff
