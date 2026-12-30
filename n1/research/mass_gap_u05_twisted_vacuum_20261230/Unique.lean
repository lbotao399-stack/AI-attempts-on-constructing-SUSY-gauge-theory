import TwistedVacuum.Ket

/-! Every realization of the lattice filled CAR gives exactly the same microscopic functional. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {n : ℕ}
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

theorem make (F : Fermions Q A) (G : Fermions Q B) (i : Q) :
    Implements F G (F.creation i) (G.creation i) := implements_letter F G (true,i)

theorem takeAway (F : Fermions Q A) (G : Fermions Q B) (i : Q) :
    Implements F G (F.removal i) (G.removal i) := implements_letter F G (false,i)

theorem implements_action [Fintype Q] (F : Fermions Q A) (G : Fermions Q B)
    (M : Matrix Q Q ℂ) : Implements F G (quantize F M) (quantize G M) :=
  implements_sum fun i => implements_sum fun j =>
    ((make F G i).mul (takeAway F G j)).scale (M i j)

theorem Implements.sub {F : Fermions Q A} {G : Fermions Q B}
    {X X' : A} {Y Y' : B} (h : Implements F G X Y) (k : Implements F G X' Y') :
    Implements F G (X - X') (Y - Y') := by
  intro U V e w
  simp only [sub_mul,mul_sub,map_sub,h e w,k e w]

variable (F : Fermions (Slot n) A) (G : Fermions (Slot n) B)

theorem implements_initial : Implements F G (initial F) (initial G) :=
  implements_sum fun x => implements_sum fun c =>
    ((make F G (x,2,c)).mul (make F G (x,3,c))).sub
      ((takeAway F G (x,0,c)).mul (takeAway F G (x,1,c)))

theorem implements_insertion : Implements F G (insertion F) (insertion G) :=
  implements_sum fun x => implements_sum fun c =>
    ((make F G (x,0,c)).mul (make F G (x,1,c))).sub
      ((takeAway F G (x,2,c)).mul (takeAway F G (x,3,c)))

variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]
variable [NormOneClass A] [NormOneClass B] [CompleteSpace A] [CompleteSpace B]

theorem functional_eq (hf : Filled F occupation) (hg : Filled G occupation) (H : Op n) (u m : ℝ) :
    functional F H u m = functional G H u m := by
  have h : Implements F G (heat F H u m) (heat G H u m) :=
    ((((implements_insertion F G).real m).exp).mul
      (((implements_action F G H).real u).exp)).mul (implements_initial F G).exp
  exact congrArg Complex.re (h.read hf hg)

#print axioms TwistedVacuum.make
#print axioms TwistedVacuum.takeAway
#print axioms TwistedVacuum.implements_action
#print axioms TwistedVacuum.Implements.sub
#print axioms TwistedVacuum.implements_initial
#print axioms TwistedVacuum.implements_insertion
#print axioms TwistedVacuum.functional_eq

end TwistedVacuum
end
