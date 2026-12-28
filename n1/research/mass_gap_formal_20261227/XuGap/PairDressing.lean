import XuGap.PairDiagonal
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Undivided local masses at arbitrary rank

For a real pair multiplier r, m = 1 - r² is the centered mass.
Symmetric dressing makes charge covariance transparent. Moving the
left factor around the determinant gives the one-sided mass pencil.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

def dressPairs (D : CBlock (FullSlot n)) (r : MajoranaPairs n → ℝ) : CBlock (FullSlot n) :=
  1 + pairDiag r * (D-1) * pairDiag r

def pairPencil (D : CBlock (FullSlot n)) (m : MajoranaPairs n → ℝ) :=
  D + pairDiag m * (1-D)

def dressedPf (D : CBlock (FullSlot n)) (r : MajoranaPairs n → ℝ) : ℂ :=
  chargePf (dressPairs D r)

theorem dressPairs_one (D : CBlock (FullSlot n)) : dressPairs D 1 = D := by
  rw [dressPairs, pairDiag_one, one_mul, mul_one]
  abel

theorem dressPairs_twice (D : CBlock (FullSlot n)) (r s : MajoranaPairs n → ℝ) :
    dressPairs (dressPairs D r) s = dressPairs D (r*s) := by
  unfold dressPairs
  rw [add_sub_cancel_left, pairDiag_mul, ← mul_assoc (pairDiag s),
    ← mul_assoc (pairDiag s), ← pairDiag_mul s r, mul_comm s r, pairDiag_mul]
  simp only [mul_assoc]

theorem dressPairs_charge (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (r : MajoranaPairs n → ℝ) :
    (dressPairs D r)ᵀ * chargeForm n = chargeForm n * dressPairs D r := by
  have hd : (D-1)ᵀ * chargeForm n = chargeForm n * (D-1) := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, hc, mul_sub, mul_one]
  rw [dressPairs, transpose_add, transpose_one, transpose_mul, transpose_mul, add_mul, one_mul,
    mul_add, mul_one, mul_assoc, mul_assoc, pairDiag_charge,
    ← mul_assoc (D-1)ᵀ, hd, mul_assoc, ← mul_assoc (pairDiag r)ᵀ (chargeForm n),
    pairDiag_charge]
  simp only [mul_assoc]

theorem dressPairs_reality (hr : respectsJ (spinReal n) D) (r : MajoranaPairs n → ℝ) :
    respectsJ (spinReal n) (dressPairs D r) :=
  (respectsJ.one _).add (((pairDiag_real r).mul (hr.sub (respectsJ.one _))).mul (pairDiag_real r))

theorem dressPairs_norm (hd : ‖D-1‖ ≤ 1) {r : MajoranaPairs n → ℝ} (hr : ∀ p, |r p| ≤ 1) :
    ‖dressPairs D r - 1‖ ≤ 1 := by
  have hp := pairDiag_norm hr
  rw [dressPairs, add_sub_cancel_left]
  exact (norm_mul_le _ _).trans (mul_le_one₀
    ((norm_mul_le _ _).trans (mul_le_one₀ hp (norm_nonneg _) hd)) (norm_nonneg _) hp)

theorem dressPairs_det (D : CBlock (FullSlot n)) (r : MajoranaPairs n → ℝ) :
    (dressPairs D r).det = (pairPencil D (1-r*r)).det := by
  rw [dressPairs, det_one_add_mul_comm, pairPencil, pairDiag_sub, pairDiag_one,
    pairDiag_mul, sub_mul, one_mul, ← mul_assoc (pairDiag r), mul_sub, mul_one,
    mul_sub, mul_one]
  congr 1
  abel

theorem dressedPf_square (hn : Even n) (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (r : MajoranaPairs n → ℝ) :
    dressedPf D r ^ 2 = (pairPencil D (1-r*r)).det :=
  (chargePf_square hn (dressPairs_charge hc r)).trans (dressPairs_det D r)

theorem dressedPf_real (hr : respectsJ (spinReal n) D) (r : MajoranaPairs n → ℝ) :
    ((dressedPf D r).re : ℂ) = dressedPf D r :=
  chargePf_real (dressPairs_reality hr r)

theorem dressedPf_nonneg (hn : Even n) (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (hr : respectsJ (spinReal n) D) (hd : ‖D-1‖ ≤ 1)
    {r : MajoranaPairs n → ℝ} (h : ∀ p, |r p| ≤ 1) :
    0 ≤ (dressedPf D r).re :=
  chargePf_nonneg hn (dressPairs_charge hc r) (dressPairs_reality hr r) (dressPairs_norm hd h)

end XuGap

#print axioms XuGap.dressPairs_one
#print axioms XuGap.dressPairs_twice
#print axioms XuGap.dressPairs_charge
#print axioms XuGap.dressPairs_reality
#print axioms XuGap.dressPairs_norm
#print axioms XuGap.dressPairs_det
#print axioms XuGap.dressedPf_square
#print axioms XuGap.dressedPf_real
#print axioms XuGap.dressedPf_nonneg
