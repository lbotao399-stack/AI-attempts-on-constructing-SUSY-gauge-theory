import XuGap.PairDiagonal
import XuGap.PfaffianAffine

/-!
# A single quaternionic line in the physical coordinates
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ}

def pairBit (p a : MajoranaPairs n) : ℝ := if a = p then 1 else 0

def pairStretch (p : MajoranaPairs n) (s : ℝ) (a : MajoranaPairs n) : ℝ :=
  if a = p then s else 1

theorem pairStretch_one (p : MajoranaPairs n) : pairStretch p 1 = 1 := by
  funext a
  simp [pairStretch]

theorem pairStretch_loss (p : MajoranaPairs n) (s : ℝ) :
    1 - pairStretch p s * pairStretch p s = (1-s^2) • pairBit p := by
  funext a
  by_cases ha : a = p <;> simp [pairStretch, pairBit, ha, pow_two]

theorem pairStretch_bit (p : MajoranaPairs n) (s : ℝ) :
    pairStretch p s * pairBit p * pairStretch p s = s^2 • pairBit p := by
  funext a
  by_cases ha : a = p <;> simp [pairStretch, pairBit, ha, pow_two]

theorem pairStretch_continuous (p : MajoranaPairs n) :
    Continuous (fun s => pairDiag (pairStretch p s)) := by
  apply continuous_matrix
  intro i j
  simp only [pairDiag, diagonal_apply, pairStretch]
  split <;> first | exact continuous_const | skip
  split <;> first | exact continuous_const | exact Complex.continuous_ofReal

variable [NeZero n]

theorem pairStretch_det (p : MajoranaPairs n) (s : ℝ) :
    (pairDiag (pairStretch p s)).det = (s : ℂ)^2 := by
  rw [pairDiag, det_diagonal, ← Equiv.prod_comp (pairOrder n)]
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single p]
  · simp [Fin.prod_univ_two, pairLabel_order, pairStretch, pow_two]
  · intro a ha
    simp [Fin.prod_univ_two, pairLabel_order, pairStretch, ha]

def lineCharge (p : MajoranaPairs n) : CBlock (FullSlot n) :=
  chargeForm n * pairDiag (pairBit p)

theorem lineCharge_scale (p : MajoranaPairs n) (s : ℝ) :
    (pairDiag (pairStretch p s))ᵀ * lineCharge p * pairDiag (pairStretch p s) =
      (s^2 : ℝ) • lineCharge p := by
  rw [lineCharge, ← mul_assoc, pairDiag_charge, mul_assoc, mul_assoc (chargeForm n),
    ← pairDiag_mul, ← pairDiag_mul, ← mul_assoc (pairStretch p s), pairStretch_bit, pairDiag_scale, Algebra.mul_smul_comm]

theorem pairStretch_charge (p : MajoranaPairs n) (s : ℝ) :
    chargeForm n -
      (pairDiag (pairStretch p s))ᵀ * chargeForm n * pairDiag (pairStretch p s) =
      (1-s^2 : ℝ) • lineCharge p := by
  have h := congrArg (pairDiag (n := n)) (pairStretch_loss p s)
  rw [pairDiag_sub, pairDiag_one, pairDiag_mul, pairDiag_scale] at h
  rw [pairDiag_charge, mul_assoc]
  rw [lineCharge, ← Algebra.mul_smul_comm, ← h, mul_sub, mul_one]

theorem lineCharge_support (p : MajoranaPairs n) (i j : FullSlot n)
    (hi : i ≠ pairOrder n (p,0)) (hj : j ≠ pairOrder n (p,0)) :
    lineCharge p i j = 0 := by
  obtain ⟨⟨a,k⟩,rfl⟩ := (pairOrder n).surjective i
  obtain ⟨⟨b,l⟩,rfl⟩ := (pairOrder n).surjective j
  have h := congrArg (fun A => A (a,k) (b,l)) (chargeForm_pairOrder n)
  simp only [submatrix_apply, pairedCharge, of_apply] at h
  rw [lineCharge, pairDiag, mul_diagonal, pairLabel_order, h]
  by_cases hb : b = p
  · subst b
    by_cases ha : a = p
    · subst a
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at hi hj
      fin_cases k <;> fin_cases l <;> simp_all [skewTwo]
    · simp [ha]
  · simp [pairBit, hb]

theorem lineCharge_affine (p : MajoranaPairs n) (A : CBlock (FullSlot n)) (s : ℝ) :
    orientedPf (A + s • lineCharge p) =
      orientedPf A + (s : ℂ) * (orientedPf (A + lineCharge p) - orientedPf A) := by
  rw [← Complex.coe_smul s]
  exact orientedPf_affine A (lineCharge p) _ (lineCharge_support p) _

end XuGap

#print axioms XuGap.pairStretch_one
#print axioms XuGap.pairStretch_loss
#print axioms XuGap.pairStretch_bit
#print axioms XuGap.pairStretch_continuous
#print axioms XuGap.pairStretch_det
#print axioms XuGap.lineCharge_scale
#print axioms XuGap.pairStretch_charge
#print axioms XuGap.lineCharge_support
#print axioms XuGap.lineCharge_affine
