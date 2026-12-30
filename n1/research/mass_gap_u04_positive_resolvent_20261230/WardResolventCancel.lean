import XuGap.WardResolventLog
import XuGap.WardResolventControl

/-!
# The extensive quadratic term cancels without a size bound

The same real coefficient must be used at the two endpoints and
in the derivative. No sign, uniformity or extensivity hypothesis
on that coefficient is needed for the identity.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured.Sea XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t A : ℝ)

def residual (n : ℕ) [NeZero n] (x : ℝ) :=
  Real.log (total n β (path m t x)) - Real.log (total n β m) -
    A * (path m t x ^ 2 - m^2)

theorem residual_deriv (e : Even n) (ht : 0 < t) :
    HasDerivAt (residual β m t A n)
      (baseline β m t n - A * (testMass m t ^ 2 - m^2)) 0 :=
  ((baseline_deriv β m t e ht).sub_const _).sub (((path_deriv m t).sub_const _).const_mul A)

theorem exact_balance (e : Even n) (ht : 0 < t) :
    balance β m t n = residual β m t A n 0 - deriv (residual β m t A n) 0 := by
  rw [(residual_deriv β m t A e ht).deriv,residual,path_zero,balance]
  ring

theorem cancel (e : Even n) (ht : 0 < t) {b d : ℝ}
    (h : |residual β m t A n 0| ≤ b)
    (h' : |deriv (residual β m t A n) 0| ≤ d) :
    |balance β m t n| ≤ b + d := by
  rw [exact_balance β m t A e ht]
  exact (abs_sub _ _).trans (add_le_add h h')

theorem stable_test (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (hz : 0 < total n β m) {b d : ℝ}
    (h : |residual β m t A n 0| ≤ b)
    (h' : |deriv (residual β m t A n) 0| ≤ d) :
    normalized β m 2 (bottom 1 t) n ≤
        cost (slotCount n) t * (Real.exp (b+d) * deficit β m t n) ∧
      deficit β m t n ≤ Real.exp (b+d) * normalized β m 2 (top t) n := by
  have p := abs_le.mp (cancel β m t A e ht h h')
  exact ⟨forward β m t e hm hm' ht hz p.2 le_rfl,
    necessary β m t e hm hm' ht hz p.1 le_rfl⟩

#print axioms XuGap.WardResolvent.residual
#print axioms XuGap.WardResolvent.residual_deriv
#print axioms XuGap.WardResolvent.exact_balance
#print axioms XuGap.WardResolvent.cancel
#print axioms XuGap.WardResolvent.stable_test

end XuGap.WardResolvent
