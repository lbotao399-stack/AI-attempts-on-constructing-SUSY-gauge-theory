import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CommutingSpectatorDeviation

theorem exponential_fee (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b :=
  Real.exp_le_exp.mpr h

theorem relative_exponential (a b : ℝ) :
    Real.exp a / Real.exp b = Real.exp (a-b) := by
  rw [Real.exp_sub]

theorem compact_fee (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    Real.exp (|a-b|) ≤ Real.exp (2*M) := by
  apply Real.exp_le_exp.mpr
  calc
    |a-b| ≤ |a|+|b| := abs_sub_le a 0 b |>.trans_eq (by simp)
    _ ≤ 2*M := by linarith

theorem second_relative_log (p1 p2 q1 q2 : ℝ) :
    p2+q2+p1*q1-(p1+q1)^2/2 =
    (p2-p1^2/2)+(q2-q1^2/2) := by ring

theorem first_marked_ratio (v0 v1 p1 j1 : ℝ) :
    (v1+v0*j1)-v0*(p1+j1)=v1-v0*p1 := by ring

theorem second_marked_ratio (v0 v1 v2 p1 p2 j1 j2 : ℝ) :
    (v2+v1*j1+v0*j2)-(v1+v0*j1)*(p1+j1)
      +v0*((p1+j1)^2-(p2+p1*j1+j2)) =
      v2-v1*p1+v0*(p1^2-p2) := by ring

#print axioms exponential_fee
#print axioms relative_exponential
#print axioms compact_fee
#print axioms second_relative_log
#print axioms first_marked_ratio
#print axioms second_marked_ratio
end CommutingSpectatorDeviation
