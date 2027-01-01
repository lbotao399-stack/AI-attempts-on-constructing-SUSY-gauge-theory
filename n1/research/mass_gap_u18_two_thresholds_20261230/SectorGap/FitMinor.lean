import SectorGap.FitChoice
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# An estimate using only d+1 rows

For d base rows and one test row, compare the measured first column
with its expansion in signed maximal minors. The calculation uses no
inverse of the measured matrix. It also applies at singular matrices.
-/

noncomputable section
namespace SectorGap.Fit
open Matrix

variable {d : ℕ}

def matrix (b : Fin d → Row d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k => (b i).2 k

def minor (b : Fin d → Row d) (z : Row d) : Coeff d :=
  (matrix b)ᵀ.cramer z.2

def gap (b : Fin d → Row d) (z : Row d) : ℝ :=
  ‖(matrix b).det * z.1 - ∑ i, minor b z i * (b i).1‖ -
    (‖(matrix b).det‖ + ∑ i, ‖minor b z i‖)

theorem minor_eq (b : Fin d → Row d) (z : Row d) (i) :
    minor b z i = ((matrix b).updateRow i z.2).det :=
  cramer_transpose_apply _ _ _

theorem eliminate (b : Fin d → Row d) (z : Row d) (v : Coeff d) :
    (∑ i, minor b z i * predict (b i) v) = (matrix b).det * predict z v := by
  change (minor b z) ⬝ᵥ ((matrix b) *ᵥ v) = (matrix b).det * (z.2 ⬝ᵥ v)
  rw [dotProduct_mulVec,← mulVec_transpose,minor,mulVec_cramer,det_transpose,
    smul_dotProduct,smul_eq_mul]

/-- This direction is exact, including the case of zero minors. -/
theorem gap_le (b : Fin d → Row d) (z : Row d) (v : Coeff d)
    (hb : ∀ i, error (b i) v ≤ 1) (hz : error z v ≤ 1) : gap b z ≤ 0 := by
  have eq : (matrix b).det * z.1 - ∑ i, minor b z i * (b i).1 =
      (matrix b).det * (z.1 - predict z v) -
      ∑ i, minor b z i * ((b i).1 - predict (b i) v) := by
    simp only [mul_sub,Finset.sum_sub_distrib,eliminate]
    abel
  rw [gap,sub_nonpos,eq]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb i)

def solve (b : Fin d → Row d) : Coeff d :=
  (matrix b).det⁻¹ • (matrix b).cramer (fun i => (b i).1)

theorem solved (b : Fin d → Row d) (h : (matrix b).det ≠ 0) (i) :
    predict (b i) (solve b) = (b i).1 := by
  have eq : matrix b *ᵥ solve b = fun i => (b i).1 := by
    rw [solve,mulVec_smul,mulVec_cramer,inv_smul_smul₀ h]
  exact congrFun eq i

theorem interpolated (b : Fin d → Row d) (z : Row d) (h : (matrix b).det ≠ 0)
    (le : ∀ i, ‖minor b z i‖ ≤ ‖(matrix b).det‖) (ok : gap b z ≤ 0) :
    error z (solve b) ≤ (d : ℝ) + 1 := by
  have eq : (matrix b).det * (z.1 - predict z (solve b)) =
      (matrix b).det * z.1 - ∑ i, minor b z i * (b i).1 := by
    rw [mul_sub,← eliminate]
    simp only [solved b h]
  rw [gap,sub_nonpos,← eq,norm_mul] at ok
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  refine ok.trans ((add_le_add_left (Finset.sum_le_sum (fun i _ => le i)) _).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms SectorGap.Fit.minor_eq
#print axioms SectorGap.Fit.eliminate
#print axioms SectorGap.Fit.gap_le
#print axioms SectorGap.Fit.solved
#print axioms SectorGap.Fit.interpolated
end SectorGap.Fit
