import Extension432
import NativeEndcaps432

/-!
The original Filled/Intertwine/Extension donors are imported unchanged
except import rewiring. This specialization compares the actual native
full bit-occupation realization and actual midpoint twoSides realization
on the same ordered polynomial, with complete matrix heat exponentials.
-/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {Q A B : Type} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

theorem implements_word (F : Fermions Q A) (G : Fermions Q B) (w : List (Letter Q)) :
    Implements F G (word F w) (word G w) := by
  induction w with
  | nil => exact implements_one F G
  | cons u w ih =>
    rw [word_cons,word_cons]
    exact (implements_letter F G u).mul ih

/-- Finite ordered polynomial, preserving repeated slots and the exact
coefficient of every scalar/word term. Empty word is the scalar term. -/
abbrev OrderedPolynomial (Q : Type) := List (ℂ × List (Letter Q))

def evaluatePolynomial (F : Fermions Q A) (p : OrderedPolynomial Q) : A :=
  (p.map fun e => e.1 • word F e.2).sum

theorem implements_polynomial (F : Fermions Q A) (G : Fermions Q B)
    (p : OrderedPolynomial Q) :
    Implements F G (evaluatePolynomial F p) (evaluatePolynomial G p) := by
  induction p with
  | nil => exact implements_zero F G
  | cons u p ih =>
    exact ((implements_word F G u.2).scale u.1).add ih

/-- Exact generator read, same as the first declarations of original Unique.lean. -/
theorem implements_quantize [Fintype Q] (F : Fermions Q A) (G : Fermions Q B)
    (M : Matrix Q Q ℂ) : Implements F G (quantize F M) (quantize G M) :=
  implements_sum fun i => implements_sum fun j =>
    (((implements_letter F G (true,i)).mul (implements_letter F G (false,j))).scale (M i j))

variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
  [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]
  [NormOneClass A] [NormOneClass B] [CompleteSpace A] [CompleteSpace B]

/-- Whole exact ordered auxiliary matrix element, with actual complete
ordered external insertion (not merely an unmarked thermal scalar).
The actual matching polynomial input is separate from its CAR realization. -/
theorem filled_polynomial_thermal [Fintype Q] [DecidableEq Q]
    (F : Fermions Q A) (G : Fermions Q B) (occ : Q → Bool)
    (hF : Filled F occ) (hG : Filled G occ)
    (H : Matrix Q Q ℂ) (u m : ℝ)
    (external mass initial : OrderedPolynomial Q) :
    F.vacuum (evaluatePolynomial F external *
      exponential (m • evaluatePolynomial F mass) *
      exponential (u • quantize F H) * exponential (evaluatePolynomial F initial)) =
    G.vacuum (evaluatePolynomial G external *
      exponential (m • evaluatePolynomial G mass) *
      exponential (u • quantize G H) * exponential (evaluatePolynomial G initial)) := by
  exact ((((implements_polynomial F G external).mul
    (((implements_polynomial F G mass).real m).exp)).mul
    (((implements_quantize F G H).real u).exp)).mul
    ((implements_polynomial F G initial).exp)).read hF hG

section Actual
variable {Q0 : Type} [Fintype Q0] [DecidableEq Q0]

/-- The literal two actual abstracted finite CAR implementations on the
same physical packed midpoint slots. No Fock isomorphism is assumed. -/
theorem actual_full_midpoint_polynomial_thermal (r : State Q0)
    (H : Mat (Bool × Q0)) (u m : ℝ)
    (external mass initial : OrderedPolynomial (Bool × Q0)) :
    let F := bitFermions (splitOcc r)
    let G := twoSides r
    F.vacuum (evaluatePolynomial F external *
      exponential (m • evaluatePolynomial F mass) *
      exponential (u • quantize F H) * exponential (evaluatePolynomial F initial)) =
    G.vacuum (evaluatePolynomial G external *
      exponential (m • evaluatePolynomial G mass) *
      exponential (u • quantize G H) * exponential (evaluatePolynomial G initial)) :=
  filled_polynomial_thermal _ _ _ (bit_filled (splitOcc r)) (two_filled r) H u m external mass initial

end Actual
end TwistedVacuum
end
#print axioms TwistedVacuum.filled_polynomial_thermal
#print axioms TwistedVacuum.actual_full_midpoint_polynomial_thermal
