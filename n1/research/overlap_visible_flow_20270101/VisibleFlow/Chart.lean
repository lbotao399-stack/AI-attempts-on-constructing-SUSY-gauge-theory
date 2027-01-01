import VisibleFlow.Start

/-! The original choice of reference readings has a unique solution on each pure label, even if the input transfers fail covariance as identities of arrays. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
namespace VisibleFlow

variable {d : ℕ} (C : Chart d)

def Works := Ready C.initial ∧ Admissible C.route quarter ∧ WeightTurn.Lift C.stamp

theorem from_good (h : C.good) : Works C :=
  ⟨of_regular _ h.1,admit_old h.2.1,h.2.2⟩

theorem solve (h : Ready C.initial) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) :
    C.meets v y ↔ y = C.coefficients v := by
  rw [Chart.meets,only_fit C.initial h p,LinearEquiv.symm_apply_eq]
  change C.reference ^ 4 • flowing C.route Unit y = _ ↔
    y = atReference C.route C.reference Unit (C.initial.E C.unit (anchor d v))
  rw [C.initial.pure C.unit p,← same_start_iff C.route [] C.ref_ne,List.append_nil,
      (empty _).1]

def adapt (h : Ready C.initial) (W : List (Layer Field d)) : Chart d :=
  { C with initial := adjust C.initial h, route := W }

theorem agrees (h : Ready C.initial) {W : List (Layer Field d)}
    (e : Equivalent C.route W) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) :
    C.meets v y ↔ (adapt C h W).meets v y := by
  rw [Chart.meets,e.up,same_match C.initial h p]
  rfl

theorem representative (h : Works C) :
    ∃ U : Chart d, U.good ∧ C.stamp = U.stamp ∧ C.reference = U.reference ∧
      Equivalent C.route U.route ∧ ∀ v, WeightTurn.PureWeight d v →
        ∀ y, (C.meets v y ↔ U.meets v y) := by
  obtain ⟨W,t,e⟩ := route h.2.1
  exact ⟨adapt C h.1 W,⟨regular _ h.1,t,h.2.2⟩,rfl,rfl,e,
    fun _ p => agrees C h.1 e p⟩

end VisibleFlow

#print axioms VisibleFlow.from_good
#print axioms VisibleFlow.solve
#print axioms VisibleFlow.agrees
#print axioms VisibleFlow.representative
