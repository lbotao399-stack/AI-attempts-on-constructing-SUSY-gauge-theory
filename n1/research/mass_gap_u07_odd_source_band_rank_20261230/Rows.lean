import ParityRank.Interlace

/-! The same-chiral partners on a conditioned line and their exact row prices. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver XuGap.ObserverRank
open scoped Matrix.L2OpNorm ComplexConjugate
variable {α ι : Type} [Fintype α] [Fintype ι]
  {A B : Matrix α ι ℂ} {Z Y X V : Matrix α α ℂ} {m : ℝ}

def pairing (m : ℝ) (A : Matrix α ι ℂ) : Matrix α α ℂ :=
  (m:ℂ) • (A*Aᴴ)

omit [Fintype α] in
theorem pairing_diag (m : ℝ) (A : Matrix α ι ℂ) (i : α) :
    pairing m A i i = (channel m A i : ℂ) := by
  simp only [pairing,channel,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul,Complex.ofReal_sum]

omit [Fintype α] in
theorem paired_bound (m : ℝ) (A : Matrix α ι ℂ) : partners m A (pairing m A) := by
  intro i j
  have h : ‖(A*Aᴴ) i j‖^2 ≤ (∑ l, ‖A i l‖^2)*(∑ l, ‖A j l‖^2) := by
    rw [mul_apply]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (sum_mul_sq_le_sq_mul_sq univ (fun l => ‖A i l‖) (fun l => ‖A j l‖))
    exact (norm_sum_le _ _).trans_eq (by simp [norm_mul])
  simp only [pairing,Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow,sq_abs,channel]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg m)).trans_eq (by ring)

omit [Fintype α] in
theorem minus_bound (m : ℝ) (A : Matrix α ι ℂ) : partners m A (-pairing m A) := by
  intro i j
  simpa only [Matrix.neg_apply,norm_neg] using paired_bound m A i j

omit [Fintype α] in
theorem transpose_bound (m : ℝ) (A : Matrix α ι ℂ) : partners m A (pairing m A)ᵀ := by
  intro i j
  rw [Matrix.transpose_apply,mul_comm]
  exact paired_bound m A j i

/-- The positive input was converted to an adjoint column by its
charge partner. Its Gram must be transposed back to source order. -/
def correction (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :=
  joined Z Y (-pairing m A) (pairing m B)ᵀ

theorem four_price (hm : 0 ≤ m) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :
    ‖trace Z * conj (trace Z) - correction m A B Z Y‖ ≤ budget m A B Z Y :=
  price_sum hm (minus_bound m A) (transpose_bound m B)

#print axioms ParityRank.pairing
#print axioms ParityRank.pairing_diag
#print axioms ParityRank.paired_bound
#print axioms ParityRank.minus_bound
#print axioms ParityRank.transpose_bound
#print axioms ParityRank.correction
#print axioms ParityRank.four_price

end ParityRank
end
