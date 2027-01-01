import ColumnTwist.Flat
import ColumnTwist.Types

/-! Covariance on the product of the curl and letter functionals. Dual and primal arguments may independently depend on all components of each differentiated factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

open LatticeGap (Factor)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

structure Stencil (Q : Type) [Fintype Q] [DecidableEq Q] where
  base : State Q
  X : Mat Q
  P : Mat Q
  create : Factor → Q → ℂ
  remove : Factor → Q → ℂ
  curl : Factor → Factor → ℂ

variable (S : Stencil Q) (p q : Factor)

def leg (b : Bool) (p : Factor) : Mat (State Q) :=
  if b then row true ((1-S.P) *ᵥ S.create p) else row false (S.remove p ᵥ* S.P)

def covariance : ℂ :=
  match kind p,kind q with
  | none,none => S.curl p q
  | some a,some b => (leg S a p * leg S b q * ket S.base S.X) S.base S.base
  | _,_ => 0

theorem cross_only (h : covariance S p q ≠ 0) :
    kind q = (kind p).map Bool.not := by
  rcases a : kind p with _ | (_ | _) <;>
    rcases b : kind q with _ | (_ | _) <;>
    first | rfl | (simp [covariance,a,b,leg,equal_types] at h)

theorem balance : Balanced (covariance S) := kind_bound _ (cross_only S)

end ColumnTwist

#print axioms ColumnTwist.cross_only
#print axioms ColumnTwist.balance
