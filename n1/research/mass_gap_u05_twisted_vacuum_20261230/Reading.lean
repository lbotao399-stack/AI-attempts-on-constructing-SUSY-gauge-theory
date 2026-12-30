import TwistedVacuum.Unique

/-! The complex reading of any filled realization. -/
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

variable (F : Fermions (Slot n) A) (G : Fermions (Slot n) B)

variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]
variable [NormOneClass A] [NormOneClass B] [CompleteSpace A] [CompleteSpace B]

def value (H : Op n) (u m : ℝ) : ℂ := F.vacuum (heat F H u m)

theorem value_eq (hf : Filled F occupation) (hg : Filled G occupation) (H : Op n) (u m : ℝ) :
    value F H u m = value G H u m := by
  have h : Implements F G (heat F H u m) (heat G H u m) :=
    ((((implements_insertion F G).real m).exp).mul
      (((implements_action F G H).real u).exp)).mul (implements_initial F G).exp
  exact h.read hf hg

#print axioms TwistedVacuum.value
#print axioms TwistedVacuum.value_eq

end TwistedVacuum
end
