import XuGap.WardImbalanceGolden

/-!
# Exact cancellation without estimating any quadratic coefficient
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem balance_pure {a b : ℝ} (hs : a+b = 3) (hp : a*b = 1) :
    3*(a-1) + (b^2-1) = 4 := by
  linarith only [hs,hp,congrArg (fun x : ℝ => x*b) hs]

theorem balance_first {t : ℝ} (ht : balanced t) :
    3*(Real.exp t ^ 2-1) + (Real.exp (-2*t) ^ 2-1) = 4 := by
  have h : Real.exp t ^ 2 * Real.exp (-t) ^ 2 = 1 := by
    rw [← mul_pow,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_pow]
  rw [show -2*t = -t + -t by ring,Real.exp_add,← pow_two]
  exact balance_pure ht h

def quadratic (A B t : ℝ) :=
  A*(Real.exp t ^ 2 - 1) + B*(Real.exp (-t) ^ 2 - 1)

theorem balance_both {t : ℝ} (ht : balanced t) (A B : ℝ) :
    3*quadratic A B t + quadratic A B (-2*t) = 4*(A+B) := by
  have h := balance_first (balanced_neg ht)
  rw [show -2*(-t) = -(-2*t) by ring] at h
  unfold quadratic
  linarith only [congrArg (fun x => A*x) (balance_first ht),congrArg (fun x => B*x) h]

#print axioms XuGap.WardImbalance.balance_pure
#print axioms XuGap.WardImbalance.balance_first
#print axioms XuGap.WardImbalance.quadratic
#print axioms XuGap.WardImbalance.balance_both

end XuGap.WardImbalance
