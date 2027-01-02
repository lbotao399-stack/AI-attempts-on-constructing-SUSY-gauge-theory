import SeedReserves.Sharing

/-! Explicit arithmetic of (10.14). The very large floor pays both affected anchors and all shared third-range flags. The unaffected remainder consumes only one of three seed shares. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

variable {r t u σ W box δ U P a c : ℝ} {J : ℕ}
    (h : Late r t u σ W box δ U P a c J)

include h in
theorem affected (ht : 0 ≤ t) (hc : 0 ≤ c) :
    P*r^4*t^2 + 12*c*J*t^2 ≤ a*t*u := by
  have he : 1 ≤ r^4 := one_le_pow₀ (by linarith only [h.radius])
  have q := mul_le_mul_of_nonneg_left he (show 0 ≤ 12*c*J*t^2 by positivity)
  linarith only [q,mul_le_mul_of_nonneg_right h.affected ht]

include h in
theorem absorb (ht : 0 ≤ t) (hc : 0 ≤ c) {n v z : ℕ} {raw positive loss money : ℝ}
    (labels : n ≤ z+4*J*v)
    (floor : 3*c*t^2*z + money + a*t*u*v ≤ positive)
    (cost : loss ≤ money + P*r^4*t^2*v +
      U*r^4*t*((r*u)^2+Real.exp (-σ*r))*n)
    (gross : positive-loss ≤ raw) :
    2*c*t^2*n ≤ raw := by
  have large := mul_le_mul_of_nonneg_right (affected h ht hc) (Nat.cast_nonneg (α := ℝ) v)
  have small := mul_le_mul_of_nonneg_right h.unaffected (Nat.cast_nonneg (α := ℝ) n)
  have used := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr labels)
    (show 0 ≤ 3*c*t^2 by positivity)
  push_cast at used
  linarith only [large,small,used,floor,cost,gross]

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.affected
#print axioms XuGap.SeedReserves.absorb
