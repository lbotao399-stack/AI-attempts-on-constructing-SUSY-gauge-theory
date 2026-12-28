import XuGap.BoundedLocality

/-!
# Even and odd parts of a bounded operator on the physical space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (g : Grading D) (X Y : H →L[ℂ] H)

def Grading.evenPart := (1/2:ℂ) • (X + g.sign * X * g.sign)
def Grading.oddPart := (1/2:ℂ) • (X - g.sign * X * g.sign)

def Grading.matches (p : Bool) : Prop := X * g.sign = g.output p * X

theorem Grading.sign_square : g.sign * g.sign = 1 :=
  ContinuousLinearMap.ext g.involution

theorem Grading.evenPart_matches : g.matches (g.evenPart X) false := by
  change g.evenPart X * g.sign = g.sign * g.evenPart X
  rw [evenPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add, mul_assoc, g.sign_square,
    mul_one,← mul_assoc,← mul_assoc,g.sign_square,one_mul,add_comm]

theorem Grading.oddPart_matches : g.matches (g.oddPart X) true := by
  change g.oddPart X * g.sign = -g.sign * g.oddPart X
  rw [oddPart,smul_mul_assoc,neg_mul,mul_smul_comm,sub_mul,mul_sub,mul_assoc,g.sign_square,
    mul_one,← mul_assoc,← mul_assoc,g.sign_square,one_mul,← smul_neg,neg_sub]

theorem Grading.parts : g.evenPart X + g.oddPart X = X := by
  unfold evenPart oddPart
  module

theorem Grading.twist_cancel {X Y : H →L[ℂ] H} (e : Commute X g.sign)
    (h : Commute X (g.sign * Y)) : Commute X Y := by
  have k := e.mul_right h
  rwa [← mul_assoc,g.sign_square,one_mul] at k

#print axioms XuGap.Grading.sign_square
#print axioms XuGap.Grading.evenPart_matches
#print axioms XuGap.Grading.oddPart_matches
#print axioms XuGap.Grading.parts
#print axioms XuGap.Grading.twist_cancel

end XuGap
