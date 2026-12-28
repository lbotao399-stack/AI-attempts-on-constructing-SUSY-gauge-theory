import XuGap.SourceBracket

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The two one-sided commutator rules in a general CAR algebra
-/

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem rule_left (A B C D X : R) (c : ℂ)
    (ha : A*X + X*A = (0:ℂ) • (1:R))
    (hb : X*B + B*X = (0:ℂ) • (1:R))
    (hc : C*X + X*C = c • (1:R))
    (hd : X*D + D*X = (0:ℂ) • (1:R)) :
    bracket (A*B - C*D) X = c • D := by
  rw [add_comm] at hb hd
  rw [bracket_diff,car_bracket ha hb,car_bracket hc hd]
  simp only [zero_smul,sub_zero,zero_sub,neg_neg]

theorem rule_right (A B C D X : R) (c : ℂ)
    (ha : A*X + X*A = (0:ℂ) • (1:R))
    (hb : B*X + X*B = c • (1:R))
    (hc : C*X + X*C = (0:ℂ) • (1:R))
    (hd : D*X + X*D = (0:ℂ) • (1:R)) :
    bracket (A*B - C*D) X = c • A := by
  rw [bracket_diff,car_bracket ha hb,car_bracket hc hd]
  simp only [zero_smul,sub_zero]

#print axioms XuGap.OriginalMeasure.Occupied.rule_left
#print axioms XuGap.OriginalMeasure.Occupied.rule_right

end XuGap.OriginalMeasure.Occupied
