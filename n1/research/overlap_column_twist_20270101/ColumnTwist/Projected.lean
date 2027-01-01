import ColumnTwist.Law
import ColumnTwist.Twist

/-! The matrix used inside each component of Short (6). Its mass and derivative coefficients can be absorbed into the linear arguments at the common chosen scale. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

open LatticeGap (Factor Raw)
open LatticeCharacter (rawQuarter)

variable {Q : Type} [Fintype Q] [DecidableEq Q] (S : Stencil Q)
variable (p q : Factor)

theorem start_turn (a : Bool) (W : Raw) :
    rawQuarter (start (covariance S) a W) = start (covariance S) a (rawQuarter W) :=
  intertwine (balance S) a W

variable (idp : S.P*S.P = S.P)
    (ran : Set.range (graph S.base S.X).mulVec = Set.range S.P.mulVec)

include idp ran

theorem line (hp : kind p = some true) (hq : kind q = some false) :
    covariance S p q = S.remove q ⬝ᵥ (graph S.base S.X-S.P) *ᵥ S.create p := by
  rw [covariance,hp,hq]
  exact regular _ _ _ _ _ idp ran

theorem opposite (hp : kind p = some true) (hq : kind q = some false) :
    covariance S q p = -covariance S p q := by
  rw [line S p q idp ran hp hq,covariance,hp,hq]
  exact regular_reverse _ _ _ _ _ idp ran

theorem residual (hp : kind p = some true) (hq : kind q = some false) :
    covariance S p q - S.remove q ⬝ᵥ graph S.base S.X *ᵥ S.create p =
      -(S.remove q ⬝ᵥ S.P *ᵥ S.create p) := by
  rw [line S p q idp ran hp hq,Matrix.sub_mulVec,dotProduct_sub]
  abel

end ColumnTwist

#print axioms ColumnTwist.start_turn
#print axioms ColumnTwist.line
#print axioms ColumnTwist.opposite
#print axioms ColumnTwist.residual
