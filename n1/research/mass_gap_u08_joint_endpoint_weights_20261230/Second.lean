import Endpoint.Lists
import Endpoint.Two

/-! One scale factor per pair among the remaining positions, rounded up. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {A t X : ℝ}

def secondBound (A t X : ℝ) (n : ℕ) :=
  (n.factorial : ℝ) * A^n * t^((n-1)/2) * X

theorem last_step (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : 0 ≤ X) (n : ℕ) (hn : 1 ≤ n) :
    A*t * (secondBound A t X (n+1) + ((n+1:ℕ):ℝ) * secondBound A t X n) ≤
      secondBound A t X (n+2) := by
  have h := zero_le_one.trans ha
  let u := ((n+1).factorial : ℝ) * A^(n+2) * t^((n+2-1)/2) * X
  have p : t^((n+1-1)/2 + 1) ≤ t^((n+2-1)/2) :=
    pow_le_pow_of_le_one ht hs (by omega)
  have a : A*t * secondBound A t X (n+1) ≤ u := by
    calc
      _ = ((n+1).factorial : ℝ) * A^(n+2) * t^((n+1-1)/2 + 1) * X := by
        unfold secondBound
        rw [pow_succ A (n+1),pow_succ t]
        ring
      _ ≤ u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) hx
  have b : A*t * (((n+1:ℕ):ℝ) * secondBound A t X n) ≤ u := by
    calc
      _ = ((n+1).factorial : ℝ) * A^(n+1) * t^((n+2-1)/2) * X := by
        unfold secondBound
        rw [Nat.factorial_succ,Nat.cast_mul,show (n+2-1)/2 = (n-1)/2 + 1 by omega,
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
  unfold secondBound u
  rw [Nat.factorial_succ (n+1),Nat.cast_mul]
  ring

#print axioms Endpoint.secondBound
#print axioms Endpoint.last_step

end Endpoint
end
