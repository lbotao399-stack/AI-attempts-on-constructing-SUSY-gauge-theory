import PairObserver.PairCost

/-! A graph-norm price on every occupied component. The unnormalized version allows zero weights. -/
noncomputable section
namespace PairObserver
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α γ : Type} [Fintype ι] [Fintype α] [Fintype γ]
open VacuumRank
variable {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  {m : ℝ}

variable [DecidableEq ι] {p : ℝ} {σ : Type} [Fintype σ]

def factor (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :=
  1 + ‖U‖ * Real.sqrt (size (response K U J))

theorem one_factor (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :
    1 ≤ factor K U J := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem factor_nonneg (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :
    0 ≤ factor K U J := zero_le_one.trans (one_factor K U J)

variable [DecidableEq α]

theorem right_price (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :
    ‖1 - Uᴴ * response K U J‖ ≤ factor K U J := by
  let H := response K U J
  refine (norm_sub_le (1 : Matrix ι ι ℂ) (Uᴴ * H)).trans (add_le_add ?_ ?_)
  · rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v‖ ≤ 1 * ‖v‖
    simp [Matrix.toEuclideanLin_apply]
  have c := Matrix.l2_opNorm_mul Uᴴ H
  rw [l2_opNorm_conjTranspose] at c
  exact c.trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (op_bound _)) (norm_nonneg _))

theorem test_norm (B : Matrix γ ι ℂ) :
    ‖B * conditioned K U J‖ ≤ ‖B * K‖ * factor K U J := by
  rw [occupied, ← Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (right_price _ _ _) (norm_nonneg _))

theorem paid_factor (hm : 0 ≤ m) (hp : 0 ≤ p) {R : ℝ} (b : ‖U‖ ≤ R)
    (d : σ → ℝ) (hd : ∀ i, 0 ≤ d i) (f : 0 < p → Nonempty (Deletions K U J p d))
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    p * m * (factor K U J)^2 ≤ 2 * p * m + 4 * R^2 * ∑ i, d i := by
  have hn := (norm_nonneg U).trans b
  rcases hp.eq_or_lt with g|g
  · rw [← g]
    simp only [mul_zero,zero_mul,zero_add]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hd i)
  obtain ⟨D⟩ := f g
  have a : (factor K U J)^2 ≤ 2 + 2 * R^2 * size (response K U J) := by
    let A := response K U J
    have h : (‖U‖ * Real.sqrt (size A))^2 ≤ R^2 * size A := by
      rw [mul_pow,Real.sq_sqrt (size_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b 2) (size_nonneg _)
    change (1 + ‖U‖ * Real.sqrt (size A))^2 ≤ 2 + 2 * R^2 * size A
    nlinarith [sq_nonneg (1 - ‖U‖ * Real.sqrt (size A))]
  refine (mul_le_mul_of_nonneg_left a (mul_nonneg hp hm)).trans_eq ?_
  rw [show 4 * R^2 * ∑ i, d i = 2 * R^2 * (2 * ∑ i, d i) by ring,
    ← delete_price g d D r]
  ring

#print axioms PairObserver.factor
#print axioms PairObserver.one_factor
#print axioms PairObserver.factor_nonneg
#print axioms PairObserver.right_price
#print axioms PairObserver.test_norm
#print axioms PairObserver.paid_factor

end PairObserver
end
