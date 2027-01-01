import ColumnTwist.Graph

/-! Raw and regular matrix elements on the same ket. Arguments are arbitrary dual rows and columns. The formula includes the sign from reversing a regular pair. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (X P : Mat Q) (x y : Q → ℂ)

theorem raw :
    (row true x * row false y * ket r X : Mat (State Q)) r r = y ⬝ᵥ graph r X *ᵥ x := by
  rw [row_pair,ket_graph]

theorem regular (idp : P * P = P)
    (ran : Set.range (graph r X).mulVec = Set.range P.mulVec) :
    (row (Q := Q) true ((1-P) *ᵥ x) * row (Q := Q) false (y ᵥ* P) * ket r X : Mat (State Q)) r r =
      y ⬝ᵥ (graph r X-P) *ᵥ x := by
  obtain ⟨a,b⟩ := graph_ident _ _ (graph_sq r X) idp ran
  rw [raw,projected _ _ _ _ a b]

theorem regular_reverse (idp : P * P = P)
    (ran : Set.range (graph r X).mulVec = Set.range P.mulVec) :
    (row (Q := Q) false (y ᵥ* P) * row (Q := Q) true ((1-P) *ᵥ x) * ket r X : Mat (State Q)) r r =
      -(y ⬝ᵥ (graph r X-P) *ᵥ x) := by
  rw [reversed,reverse_zero x y P idp,zero_mul,zero_sub,← row_pair,regular _ _ _ _ _ idp ran]

theorem equal_types (b : Bool) :
    (row b x * row b y * ket r X : Mat (State Q)) r r = 0 :=
  vanish_pair _ (build_turn r X _) b x y

theorem raw_excess (idp : P * P = P)
    (ran : Set.range (graph r X).mulVec = Set.range P.mulVec) :
    (row true x * row false y * ket r X : Mat (State Q)) r r -
      (row (Q := Q) true ((1-P) *ᵥ x) * row (Q := Q) false (y ᵥ* P) * ket r X : Mat (State Q)) r r =
      y ⬝ᵥ P *ᵥ x := by
  rw [regular _ _ _ _ _ idp ran,raw,Matrix.sub_mulVec,dotProduct_sub,sub_sub_cancel]

end ColumnTwist

#print axioms ColumnTwist.raw
#print axioms ColumnTwist.regular
#print axioms ColumnTwist.regular_reverse
#print axioms ColumnTwist.equal_types
#print axioms ColumnTwist.raw_excess
