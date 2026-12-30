import PairObserver.Reduction

/-! An unnormalized quadratic bound with exactly one deletion or one addition in every error term. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}
variable {δ μ : Type} [Fintype δ] [Fintype μ]
  {p : ℝ} {d : δ → ℝ} {w : μ → ℝ}

def pay (a z u V t D W : ℝ) : ℝ :=
  a^2 * (u^2*t + 2*V^2*D) + 2*z^2*W

theorem quad_three {r t : ℝ} (ht : 0 ≤ t) (h : 0 ≤ r)
    {a z s u V e f D W : ℝ} (c : r ≤ 2 * s * (a * (u + V * e) + z * f))
    (he : t * e^2 = 2 * D) (hf : t * f^2 = 2 * W) :
    t * r^2 ≤ 12 * s^2 * pay a z u V t D W := by
  have b : (a * (u + V * e) + z * f)^2 ≤
      3 * ((a*u)^2 + (a*V*e)^2 + (z*f)^2) := by
    linarith only [sq_nonneg (a*u-a*V*e),sq_nonneg (a*u-z*f),sq_nonneg (a*V*e-z*f)]
  have q : r^2 ≤ (2*s)^2 * (3 * ((a*u)^2 + (a*V*e)^2 + (z*f)^2)) := by
    refine (pow_le_pow_left₀ h c 2).trans ?_
    rw [mul_pow _ (a * _ + _)]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left q ht).trans_eq ?_
  unfold pay
  linear_combination (12*s^2*a^2*V^2)*he + (12*s^2*z^2)*hf

theorem pay_remainder (A : Cut E K H u) (B : RowBound K H U V)
    (h : ‖residual H Z W‖ ≤ 1) (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) (hp : 0 < p)
    (f : Deletions K U J p d) (l : Additions (conditioned K U J) W p w) :
    p * m * variation E (outside (residual H Z W) (conditioned K U J)) x y ^ 2 ≤
    12 * (‖x‖*‖y‖)^2 *
      pay (1+‖Z‖*hs W) ‖Z‖ u V (p*m) (∑ i, d i) (∑ j, w j) := by
  apply quad_three (mul_pos hp hm).le (var_nonneg _ _ _ _)
    (show _ ≤ 2 * (‖x‖*‖y‖) * ((1+‖Z‖*hs W) *
        (u + V * hs (response K U J)) + ‖Z‖ * hs (W * conditioned K U J)) from
      outside_var E x y A B h hm r f.left f.right)
  · rw [hs_sq]
    exact delete_price hp d f r
  rw [hs_sq]
  exact append_price hp w l f.left r

#print axioms PairObserver.pay
#print axioms PairObserver.quad_three
#print axioms PairObserver.pay_remainder

end PairObserver
end
