import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
namespace WardFlatCovarianceReference

theorem offdiag_zero (x : ℝ) (h : x = -x) : x=0 := by linarith
theorem same_diagonal (a b c : ℝ) (hab : a=b) (hbc : b=c) : a=b ∧ a=c :=
  ⟨hab,hab.trans hbc⟩

-- Ordered ring resolvent identity; inverse of a matrix model needn't commute.
theorem resolvent_difference {R : Type*} [Ring R] (A B Ai Bi : R)
    (hA : Ai*A=1) (hB : B*Bi=1) :
    Ai*(B-A)*Bi=Ai-Bi := by
  rw [mul_sub, sub_mul, mul_assoc Ai B Bi, hB, mul_one, hA, one_mul]

theorem three_term_split {R : Type*} [Ring R] (U V C D Ut Vt : R) :
    U*C*Ut - V*D*Vt =
      (U-V)*C*Ut + V*(C-D)*Ut + V*D*(Ut-Vt) := by
  simp only [sub_mul,mul_sub]
  abel

theorem covariance_sum_bound (a b E : ℝ) (hE : 0≤E)
    (ha : |a|≤E) (hb : |b|≤E) : |(a+b)/2|≤E := by
  have ha0 := abs_le.mp ha
  have hb0 := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [ha0.1,hb0.1], by linarith [ha0.2,hb0.2]⟩

#print axioms offdiag_zero
#print axioms same_diagonal
#print axioms resolvent_difference
#print axioms three_term_split
#print axioms covariance_sum_bound
end WardFlatCovarianceReference
