import ColumnTwist.Replace

/-! The graph ket evaluated on the reference occupation. The list order is arbitrary, and the two-letter reading needs no determinant normalization. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (X : Mat Q) (l : List (Q × Q))

def build := (l.map (step r X)).prod

theorem build_turn : turn (build r X l) = build r X l := by
  induction l with
  | nil => exact map_one _
  | cons p l ih => rw [show build r X (p::l) = step r X p * build r X l from rfl,
                       map_mul,ih,step_turn]

theorem build_empty : build r X l r r = 1 := by
  induction l with
  | nil => exact Matrix.one_apply_eq r
  | cons p l ih =>
    change (step r X p * build r X l) r r = _
    rw [step_empty,ih]

theorem build_pair (i j : Q) (e : l.Nodup) :
    rawPair r (build r X l) j i =
      rawPair r 1 j i + if (j,i) ∈ l then gain r X j i else 0 := by
  induction l with
  | nil => simp [build]
  | cons p l ih =>
    rw [List.nodup_cons] at e
    rw [show build r X (p::l) = step r X p * build r X l from rfl,
      step_pair,build_empty,mul_one,ih e.2]
    by_cases q : (j,i) = p
    · subst p; simp [e.1]
    · simp [q]

end ColumnTwist

#print axioms ColumnTwist.build_turn
#print axioms ColumnTwist.build_empty
#print axioms ColumnTwist.build_pair
