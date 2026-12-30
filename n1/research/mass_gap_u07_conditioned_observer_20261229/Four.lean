import PairObserver.Observed

/-! Remove both endpoints only when both belong to the unreconstructed low term. -/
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

def outside (P L : Matrix ι ι ℂ) := L - P * L * Pᴴ

omit [DecidableEq γ] in
theorem four (L : Matrix ι ι ℂ) :
    outside (residual H Z W) L =
      (H * L + (H * Lᴴ * (1-H)ᴴ)ᴴ) +
      (reading H Z W * L * (1-H)ᴴ +
        (reading H Z W * Lᴴ * (residual H Z W)ᴴ)ᴴ) := by
  unfold outside residual
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sub,
    conjTranspose_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  abel

omit [DecidableEq γ] in
theorem price_parts (L : Matrix ι ι ℂ) :
    variation E (outside (residual H Z W) L) x y ≤
      (variation E (H * L) x y + variation E (H * Lᴴ * (1-H)ᴴ) y x) +
      (variation E (reading H Z W * L * (1-H)ᴴ) x y +
        variation E (reading H Z W * Lᴴ * (residual H Z W)ᴴ) y x) := by
  rw [four]
  refine ((var_add _ _ _ _ _).trans
    (add_le_add (var_add _ _ _ _ _) (var_add _ _ _ _ _))).trans_eq ?_
  rw [adjoint_var,adjoint_var]

omit [DecidableEq γ] in
theorem dual_cut (d : ∀ i, E.P i * H = H * E.P i) (i : σ) :
    E.P i * (1-H)ᴴ = (1-H)ᴴ * E.P i := by
  refine commute_adjoint E (1-H) ?_ i
  intro j
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,d]

theorem bare_above (d : ∀ i, E.P i * H = H * E.P i)
    (e : ∀ i, E.P i * K = K * E.P i) (a : ‖H*K‖ ≤ u) (c : ‖H*K*Uᴴ‖ ≤ V) :
    variation E (H * conditioned K U J) x y ≤ ‖x‖ * ‖y‖ * priceHigh K U J u V := by
  have q := high_var (J:=J) E x y (diag_product E d e)
    (fun i => show E.P i * 1 = 1 * E.P i by simp) unit_bound a c
  rwa [Matrix.mul_one] at q

#print axioms PairObserver.outside
#print axioms PairObserver.four
#print axioms PairObserver.price_parts
#print axioms PairObserver.dual_cut
#print axioms PairObserver.bare_above

end PairObserver
end
