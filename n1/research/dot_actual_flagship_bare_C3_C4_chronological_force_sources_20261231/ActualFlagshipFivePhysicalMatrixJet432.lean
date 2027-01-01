import ActualFlagshipBareJointNoiseSecond432
import Mathlib.Tactic.NoncommRing

/-! Exact ordered five-factor second physical matrix jet used by
the literal centered bond. Its second logarithmic coefficient is
the actual group product coefficient minus half the first square;
the formula is noncommutative before taking the iPauli read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

/-- Exact finite second product coefficient of the five physical
factors exp(t a_i+t² b_i), in their actual stored order. -/
def actualFlagshipFiveProduct2Matrix432
    (a b:Fin 5→Mat2):Mat2:=
  (∑ i, b i+(1/2:ℂ) • (a i*a i))+
    ∑ i:Fin 5,∑ j:Fin 5,if i<j then a i*a j else 0

theorem actualFlagshipFiveLog2Matrix432
    (a b:Fin 5→Mat2):
    actualFlagshipFiveProduct2Matrix432 a b-
      (1/2:ℂ) • ((∑ i,a i)*(∑ i,a i))=
    (∑ i,b i)+(1/2:ℂ) •
      (∑ i:Fin 5,∑ j:Fin 5,if i<j then a i*a j-a j*a i else 0):=by
  simp only [actualFlagshipFiveProduct2Matrix432,Fin.sum_univ_succ]
  norm_num
  -- The scalar 1/2 is central in the actual matrix algebra.
  simp only [Algebra.smul_def]
  noncomm_ring

/-- The exact two ordered residual factors exp(t B)
exp(-t Z1-t² Z2) have the same second Lie coefficient after
subtracting half the square of the first coefficient. -/
theorem actualFlagshipRelativeNoiseLog2Matrix432
    (B Z1 Z2:Mat2):
    (1/2:ℂ) • (B*B)+(-Z2+(1/2:ℂ) • (Z1*Z1))-B*Z1-
      (1/2:ℂ) • ((B-Z1)*(B-Z1))=
      -Z2-(1/2:ℂ) • (B*Z1-Z1*B):=by
  simp only [Algebra.smul_def]
  noncomm_ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipFiveLog2Matrix432
#print axioms Step17Source.Occupied.Marked.actualFlagshipRelativeNoiseLog2Matrix432
