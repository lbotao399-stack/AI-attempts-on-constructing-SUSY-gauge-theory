import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

variable {R : Type*} [Ring R]

/-- Ordered words on one fixed canonical coordinate.
    False denotes the centered letter. -/
def word (X Y : R) : List Bool → R
  | [] => 1
  | h :: t => (if h then Y else X) * word X Y t

theorem xyx {X Y : R} (xx : X*X = 0) (c : X*Y+Y*X = 1) :
    X*(Y*X) = X := by
  have h : X*Y = 1-Y*X := by rw [← c]; abel
  rw [← mul_assoc, h, sub_mul, one_mul, mul_assoc, xx, mul_zero, sub_zero]

/-- One reduction on a coordinate shared by all blocks at a cut.
    Do not normal order each block in isolation. -/
theorem reduce {X Y : R} (xx : X*X = 0) (yy : Y*Y = 0)
    (c : X*Y+Y*X = 1) (s : List Bool) :
    word X Y s = 0 ∨ word X Y s = 1 ∨ word X Y s = X ∨
    word X Y s = Y ∨ word X Y s = X*Y ∨ word X Y s = Y*X := by
  have c' : Y*X+X*Y = 1 := by rw [add_comm, c]
  have h₁ := xyx xx c
  have h₂ := xyx yy c'
  have h₃ : X * (X * Y) = 0 := by rw [← mul_assoc, xx, zero_mul]
  have h₄ : Y * (Y * X) = 0 := by rw [← mul_assoc, yy, zero_mul]
  induction s with
  | nil => simp [word]
  | cons b s ih =>
    rcases ih with h|h|h|h|h|h <;> cases b <;>
      simp [word, h, xx, yy, h₁, h₂, h₃, h₄]

theorem two_terms {X Y : R} (c : X*Y+Y*X = 1) (P Q : R) :
    P * (X*Y) * Q = P*Q - P*(Y*X)*Q := by
  have h : X*Y = 1-Y*X := by rw [← c]; abel
  rw [h, mul_sub, sub_mul, mul_one]

/-- Evaluation of cut excitations respects products. -/
theorem on_ket {A : Type*} [Semiring A] (eval : A →+* R) (F G : A) (v : R) :
    eval (F * G) * v = eval F * (eval G * v) := by rw [map_mul, mul_assoc]

/-- Multiplying after a conditional integral is linear. -/
theorem factor_sum {ι : Type*} (I : Finset ι)
    (v : ι → R) (P : R) : ∑ i ∈ I, P * v i = P * ∑ i ∈ I, v i :=
  (Finset.mul_sum _ _ _).symm

#print axioms Overlap.CoincidentSource.word
#print axioms Overlap.CoincidentSource.xyx
#print axioms Overlap.CoincidentSource.reduce
#print axioms Overlap.CoincidentSource.two_terms
#print axioms Overlap.CoincidentSource.on_ket
#print axioms Overlap.CoincidentSource.factor_sum

end Overlap.CoincidentSource
