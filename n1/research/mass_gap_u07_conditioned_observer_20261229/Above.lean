import PairObserver.Geometry

/-! The original high complement of the conditional matrix, with an optional diagonal cutoff on the other endpoint. -/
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

def priceHigh (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ)
    (u V : ℝ) : ℝ := u + V * hs (response K U J)

omit [DecidableEq α] in
theorem high_split :
    H * conditioned K U J = H * K - (H * K * Uᴴ) * response K U J := by
  rw [occupied, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (H*K)]

theorem high_op (a : ‖H*K‖ ≤ u) (c : ‖H*K*Uᴴ‖ ≤ V) :
    ‖H * conditioned K U J‖ ≤ priceHigh K U J u V := by
  rw [high_split]
  exact (norm_sub_le _ _).trans (add_le_add a ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul c (hs_bound _) (norm_nonneg _) ((norm_nonneg _).trans c))))

theorem diag_product (a : ∀ i, E.P i * H = H * E.P i)
    (b : ∀ i, E.P i * B = B * E.P i) (i : σ) :
    E.P i * (H * B) = H * B * E.P i := by
  rw [← Matrix.mul_assoc,a,Matrix.mul_assoc,b,← Matrix.mul_assoc]

theorem high_var (d : ∀ i, E.P i * (H * K) = H * K * E.P i)
    (e : ∀ i, E.P i * B = B * E.P i) (h : ‖B‖ ≤ 1)
    (a : ‖H*K‖ ≤ u) (c : ‖H*K*Uᴴ‖ ≤ V) :
    variation E (H * conditioned K U J * B) x y ≤ ‖x‖ * ‖y‖ * priceHigh K U J u V := by
  rw [high_split,Matrix.sub_mul,priceHigh,mul_add]
  refine (var_sub _ _ _ _ _).trans (add_le_add ?_ ?_)
  · refine (var_operator E _ _ _ (diag_product E d e)).trans ?_
    have t := ((Matrix.l2_opNorm_mul (H*K) B).trans
      (mul_le_of_le_one_right (norm_nonneg (H*K)) h)).trans a
    rw [mul_comm (‖x‖ * ‖y‖),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (norm_nonneg _))
      (norm_nonneg _)
  let A := response K U J
  have z := (hs_right B (H*K*Uᴴ*A)).trans (mul_le_of_le_one_right (hs_nonneg _) h)
  refine (var_hs _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact z.trans ((hs_left _ _).trans (mul_le_mul_of_nonneg_right c (hs_nonneg _)))

#print axioms PairObserver.priceHigh
#print axioms PairObserver.high_split
#print axioms PairObserver.high_op
#print axioms PairObserver.diag_product
#print axioms PairObserver.high_var

end PairObserver
end
