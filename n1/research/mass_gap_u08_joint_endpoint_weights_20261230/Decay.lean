import Endpoint.Bound
import Mathlib.Data.Nat.Factorial.Basic

/-! One power of the radial scale per two independent positions. A paid singleton supplies the odd power. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {A t X : ℝ} {d : ℕ}

def bound (A t X : ℝ) (d n : ℕ) :=
  (n.factorial : ℝ) * A^n * t^((n+d)/2) * X

theorem two_step (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : 0 ≤ X) (d n : ℕ) :
    A*t * (bound A t X d (n+1) + ((n+1:ℕ):ℝ) * bound A t X d n) ≤
      bound A t X d (n+2) := by
  have h := zero_le_one.trans ha
  let u := ((n+1).factorial : ℝ) * A^(n+2) * t^((n+2+d)/2) * X
  have p : t^((n+1+d)/2 + 1) ≤ t^((n+2+d)/2) :=
    pow_le_pow_of_le_one ht hs (by omega)
  have a : A*t * bound A t X d (n+1) ≤ u := by
    calc
      _ = ((n+1).factorial : ℝ) * A^(n+2) * t^((n+1+d)/2 + 1) * X := by
        unfold bound
        rw [pow_succ A (n+1),pow_succ t]
        ring
      _ ≤ u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) hx
  have b : A*t * (((n+1:ℕ):ℝ) * bound A t X d n) ≤ u := by
    calc
      _ = ((n+1).factorial : ℝ) * A^(n+1) * t^((n+2+d)/2) * X := by
        unfold bound
        rw [Nat.factorial_succ,Nat.cast_mul,show (n+2+d)/2 = (n+d)/2 + 1 by omega,
          pow_succ t,pow_succ A]
        ring
      _ ≤ u := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (by positivity)) hx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (by positivity)
  rw [mul_add]
  refine (add_le_add a b).trans ?_
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : (2:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hl hu).trans_eq ?_
  unfold bound u
  rw [Nat.factorial_succ (n+1),Nat.cast_mul]
  ring

#print axioms Endpoint.bound
#print axioms Endpoint.two_step

end Endpoint
end
