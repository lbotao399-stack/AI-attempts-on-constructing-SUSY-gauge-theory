import Endpoint.Column
import ExteriorRead.One

/-! An unrestricted singleton is paid by odd complete words on the original retained output. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
open Matrix ExteriorRead
variable {ι η : Type} [Fintype ι] [Fintype η]
  {R u : ℝ} {c : σ → ℝ} {p : α → σ → ℝ}

variable {β : Type} [Fintype β] [DecidableEq β]
  {m d n o : ℝ} {z : α}

omit [NormedSpace ℂ F] in
theorem free_single (V : Matrix η ι ℂ) (B : Matrix ι β ℂ) (K J : Matrix β β ℂ)
    (P : Frame σ β R) (hm : 0 ≤ m)
    (hk : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ))
    (hj : J * Jᴴ = 1) (S : Split V (V*(B*K*Bᴴ)) d n o)
    (hd : 0 ≤ d) (hn : 0 ≤ n) (ho : 0 ≤ o)
    (hw : ∀ x i, 0 ≤ w x i) (hv : ∀ i, w z i ≤ 1)
    (h : ∀ i, ‖Y [(z,i)]‖ = ‖col (V * (B*K*J)) P i‖) :
    m * value w Y [z] ^ 2 ≤ 2*d*R^2*n*o := by
  refine le_trans ?_ (on_single V B K J P hm hk hj S hd hn ho)
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (value_pos hw _ _) ?_ 2) hm
  rw [value,run,single]
  refine sum_le_sum fun i _ => ?_
  rw [run,h]
  exact mul_le_of_le_one_left (norm_nonneg _) (hv _)

theorem base_price {X T W : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ht : 0 ≤ T)
    (h : T ≤ W * (n + X)) (b : m * X^2 ≤ 2*d*R^2*n*o) :
    m * (T^2/n) ≤ 2*W^2 * (m*n + 2*d*R^2*o) := by
  rw [← mul_div_assoc, div_le_iff₀ hn]
  have v : (n+X)^2 ≤ 2*(n^2 + X^2) := by linarith [sq_nonneg (n-X)]
  have c := pow_le_pow_left₀ ht h 2
  rw [mul_pow] at c
  refine (mul_le_mul_of_nonneg_left
    (c.trans (mul_le_mul_of_nonneg_left v (sq_nonneg _))) hm.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg W)]

#print axioms Endpoint.free_single
#print axioms Endpoint.base_price

end Endpoint
end
