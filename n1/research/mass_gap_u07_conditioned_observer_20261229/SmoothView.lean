import PairObserver.Ridge

/-! A bounded reconstruction at every observer singularity. The residual is a low contraction. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
variable (H : Matrix ι ι ℂ) (W : Matrix γ ι ℂ) (a : ℝ)

def sample := (a:ℂ) • (W * (1-H))

def reconstruct := (a:ℂ) • (shrink (sample H W a) * (sample H W a)ᴴ)

omit [DecidableEq γ] [Fintype γ] in
theorem sample_low (hh : H*H = H) : sample H W a * H = 0 := by
  simp [sample,Matrix.smul_mul,Matrix.mul_assoc,Matrix.sub_mul,hh]

omit [DecidableEq γ] in
theorem ridge_high (hh : H*H = H) : shrink (sample H W a) * H = H := by
  have b : guard (sample H W a) * H = H := by
    rw [guard,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,sample_low H W a hh,
      Matrix.mul_zero,add_zero]
  have c := congrArg (shrink (sample H W a) * ·) b
  dsimp only at c
  rw [← Matrix.mul_assoc,shrink_left,Matrix.one_mul] at c
  exact c.symm

omit [DecidableEq γ] in
theorem ridge_exact : reading H (reconstruct H W a) W = 1 - shrink (sample H W a) := by
  let A := sample H W a
  have s := shrink_left A
  rw [guard,Matrix.mul_add,Matrix.mul_one] at s
  refine eq_sub_iff_add_eq.mpr ?_
  rw [add_comm]
  refine Eq.trans ?_ s
  have d : reading H (reconstruct H W a) W = shrink A * (Aᴴ*A) := by
    unfold reading reconstruct
    change ((a:ℂ) • (shrink A * Aᴴ)) * W * (1-H) = _
    rw [Matrix.mul_assoc, Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  rw [d]

omit [DecidableEq γ] in
theorem ridge_residual (hh : H*H = H) :
    residual H (reconstruct H W a) W = shrink (sample H W a) * (1-H) := by
  rw [residual, ridge_exact, Matrix.mul_sub, Matrix.mul_one,ridge_high H W a hh]
  abel

theorem ridge_bound (ha : 0 ≤ a) : ‖reconstruct H W a‖ ≤ a/2 := by
  let A := sample H W a
  change ‖(a:ℂ) • (shrink A * Aᴴ)‖ ≤ _
  rw [norm_smul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg ha,
    ← l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    shrink_real]
  exact (mul_le_mul_of_nonneg_left (shrink_gain A) ha).trans_eq (by ring)

omit [DecidableEq γ] in
theorem ridge_view (hh : H*H = H) (hl : ‖1-H‖ ≤ 1) :
    ‖residual H (reconstruct H W a) W‖ ≤ 1 := by
  rw [ridge_residual H W a hh]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_one₀ (shrink_contract _) (norm_nonneg _) hl)

#print axioms PairObserver.sample
#print axioms PairObserver.reconstruct
#print axioms PairObserver.sample_low
#print axioms PairObserver.ridge_high
#print axioms PairObserver.ridge_exact
#print axioms PairObserver.ridge_residual
#print axioms PairObserver.ridge_bound
#print axioms PairObserver.ridge_view

end PairObserver
end
