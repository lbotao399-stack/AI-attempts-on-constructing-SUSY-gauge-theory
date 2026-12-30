import TwistedVacuum.Semigroup

/-! An arbitrary realization of the finite CAR with a prescribed filled state. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]

structure Fermions (Q A : Type) [NormedRing A] [NormedAlgebra ℂ A] where
  creation : Q → A
  removal : Q → A
  vacuum : A →L[ℂ] ℂ

abbrev Letter (Q : Type) := Bool × Q

def letter (F : Fermions Q A) (u : Letter Q) :=
  if u.1 then F.creation u.2 else F.removal u.2

def word (F : Fermions Q A) (w : List (Letter Q)) := (w.map (letter F)).prod

theorem word_cons (F : Fermions Q A) (u : Letter Q) (w : List (Letter Q)) :
    word F (u :: w) = letter F u * word F w := rfl

theorem word_append (F : Fermions Q A) (u v : List (Letter Q)) :
    word F (u ++ v) = word F u * word F v := by simp [word]

def contraction [DecidableEq Q] (u v : Letter Q) : ℂ :=
  if u.1 ≠ v.1 ∧ u.2 = v.2 then 1 else 0

structure Filled [DecidableEq Q] (F : Fermions Q A) (occ : Q → Bool) : Prop where
  normalized : F.vacuum 1 = 1
  car : ∀ u v, letter F u * letter F v + letter F v * letter F u = contraction u v • (1:A)
  left : ∀ u : Letter Q, u.1 ≠ occ u.2 → ∀ X, F.vacuum (letter F u * X) = 0
  right : ∀ u : Letter Q, u.1 = occ u.2 → ∀ X, F.vacuum (X * letter F u) = 0

theorem move_one [DecidableEq Q] {F : Fermions Q A} {occ : Q → Bool}
    (h : Filled F occ) (u v : Letter Q) (X Y : A) :
    F.vacuum (X * letter F u * (letter F v * Y)) =
      contraction u v * F.vacuum (X * Y) -
        F.vacuum (X * letter F v * (letter F u * Y)) := by
  apply eq_sub_of_add_eq
  rw [← map_add,mul_assoc,mul_assoc X (letter F v),← mul_add,
    ← mul_assoc (letter F u),← mul_assoc (letter F v),← add_mul,h.car,
    smul_mul_assoc,one_mul,mul_smul_comm,map_smul,smul_eq_mul]

#print axioms TwistedVacuum.Fermions
#print axioms TwistedVacuum.Letter
#print axioms TwistedVacuum.letter
#print axioms TwistedVacuum.word
#print axioms TwistedVacuum.word_cons
#print axioms TwistedVacuum.word_append
#print axioms TwistedVacuum.contraction
#print axioms TwistedVacuum.Filled
#print axioms TwistedVacuum.move_one

end TwistedVacuum
end
