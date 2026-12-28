import XuGap.ChargePolynomial

/-!
# Real weights on individual quaternionic spin pairs

A pair holds the same site, chirality and colour with the two spin
indices inside that chirality. The charge and quaternionic symmetry
are preserved even for weights depending on all three labels.
-/

noncomputable section
open Matrix
open scoped Kronecker Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ}

def pairLabel (i : FullSlot n) : MajoranaPairs n := ((i.2.1,i.1.1),i.2.2)

theorem pairLabel_order (a : Paired (MajoranaPairs n)) :
    pairLabel (pairOrder n a) = a.1 := rfl

def pairDiag (r : MajoranaPairs n → ℝ) : CBlock (FullSlot n) :=
  diagonal (fun i => (r (pairLabel i) : ℂ))

theorem pairDiag_one : pairDiag (1 : MajoranaPairs n → ℝ) = 1 := by
  simp [pairDiag]

theorem pairDiag_sub (r s : MajoranaPairs n → ℝ) :
    pairDiag (r-s) = pairDiag r - pairDiag s := by
  ext i j
  by_cases h : i = j <;> simp [pairDiag, diagonal_apply, h]

theorem pairDiag_add (r s : MajoranaPairs n → ℝ) :
    pairDiag (r+s) = pairDiag r + pairDiag s := by
  ext i j
  by_cases h : i = j <;> simp [pairDiag, diagonal_apply, h]

theorem pairDiag_scale (t : ℝ) (r : MajoranaPairs n → ℝ) :
    pairDiag (t • r) = t • pairDiag r := by
  ext i j
  by_cases h : i = j <;> simp [pairDiag, diagonal_apply, h, Complex.real_smul]

theorem pairDiag_bar (r : MajoranaPairs n → ℝ) :
    barBlock (pairDiag r) = pairDiag r := by
  ext i j
  by_cases h : i = j <;> simp [pairDiag, diagonal_apply, barBlock, h]

theorem pairDiag_transpose (r : MajoranaPairs n → ℝ) :
    (pairDiag r)ᵀ = pairDiag r := by
  ext i j
  by_cases h : i = j
  · rw [h, transpose_apply]
  · simp [pairDiag, diagonal_apply, h, Ne.symm h]

variable [NeZero n]

theorem pairDiag_mul (r s : MajoranaPairs n → ℝ) :
    pairDiag (r*s) = pairDiag r * pairDiag s := by
  simp [pairDiag, diagonal_mul_diagonal]

theorem pairDiag_real (r : MajoranaPairs n → ℝ) :
    respectsJ (spinReal n) (pairDiag r) := by
  rw [respectsJ, pairDiag_bar]
  ext ⟨⟨h,a⟩,b⟩ ⟨⟨k,c⟩,d⟩
  rw [pairDiag, diagonal_mul, mul_diagonal]
  by_cases hb : b = d <;> by_cases hh : h = k <;>
    simp [spinReal, liftSpin, boxJ, kronecker_apply, Matrix.one_apply, pairLabel, hb, hh, mul_comm]

theorem pairDiag_grade (r : MajoranaPairs n → ℝ) :
    pairDiag r * spinGrade n = spinGrade n * pairDiag r := by
  ext ⟨⟨h,a⟩,b⟩ ⟨⟨k,c⟩,d⟩
  rw [pairDiag, diagonal_mul, mul_diagonal]
  by_cases hb : b = d <;> fin_cases h <;> fin_cases k <;>
    simp [spinGrade, liftSpin, boxChir, sigmaZ, kronecker_apply, Matrix.one_apply,
      pairLabel, hb, mul_comm]

theorem pairDiag_charge (r : MajoranaPairs n → ℝ) :
    (pairDiag r)ᵀ * chargeForm n = chargeForm n * pairDiag r := by
  have hr := pairDiag_real r
  rw [respectsJ, pairDiag_bar] at hr
  rw [pairDiag_transpose, chargeForm, mul_neg, neg_mul, ← mul_assoc, hr, mul_assoc,
    pairDiag_grade, mul_assoc]

theorem pairDiag_norm {r : MajoranaPairs n → ℝ} (hr : ∀ p, |r p| ≤ 1) :
    ‖pairDiag r‖ ≤ 1 := by
  apply matrixHilbertBound _ zero_le_one
  intro x
  rw [one_pow, one_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pairDiag, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hr _)) 2

end XuGap

#print axioms XuGap.pairLabel_order
#print axioms XuGap.pairDiag_one
#print axioms XuGap.pairDiag_sub
#print axioms XuGap.pairDiag_add
#print axioms XuGap.pairDiag_scale
#print axioms XuGap.pairDiag_bar
#print axioms XuGap.pairDiag_transpose
#print axioms XuGap.pairDiag_mul
#print axioms XuGap.pairDiag_real
#print axioms XuGap.pairDiag_grade
#print axioms XuGap.pairDiag_charge
#print axioms XuGap.pairDiag_norm
