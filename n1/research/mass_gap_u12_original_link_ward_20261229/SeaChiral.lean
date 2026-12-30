import XuGap.ChiralPartners
import XuGap.SeaCharge
import XuGap.AxialSymmetry

/-!
# A compulsory pair with the original quaternionic partner

All rows below are the same chiral lines that occur in the occupied
coefficient expansion. No reality condition is imposed on the row.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} (l : Line n)

theorem chir_col : chir *ᵥ star l.row = l.sign • star l.row := by
  have h := congrArg star l.chiral
  rw [Matrix.star_vecMul,star_smul] at h
  change star chir *ᵥ star l.row = conj l.sign • star l.row at h
  rwa [chir_star,l.real] at h

theorem mate_col : dualRow (partner l.row) = l.sign • star l.row := by
  have t : (liftSpin spinJ : Op n)ᵀ = -liftSpin spinJ := by
    have e := skewJ_transpose (n := n)
    rw [Matrix.transpose_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have g : -liftSpin (n := n) spinJ = charge * chir := by
    rw [charge_factor,mul_assoc,chir_sq,mul_one]
  change -charge *ᵥ ((star l.row) ᵥ* liftSpin spinJ) = _
  rw [← Matrix.mulVec_transpose,t,g,Matrix.mulVec_mulVec,← mul_assoc,
    charge_inverse,one_mul,chir_col]

def bilinear (G : Op n) (u v : Slot n → ℂ) := (u ᵥ* G) ⬝ᵥ dualRow v

theorem pair_diagonal (G : Op n) :
    l.sign * bilinear G l.row (partner l.row) = evalRow l.row G := by
  rw [bilinear,mate_col,dotProduct_smul,smul_eq_mul,← mul_assoc,l.square,one_mul]
  rfl

theorem diagonal_adjoint (G : Op n) (h : star G * chir = chir * G) :
    evalRow l.row (star G) = evalRow l.row G := by
  have hn : l.sign ≠ 0 := left_ne_zero_of_mul (l.square.trans_ne one_ne_zero)
  apply mul_left_cancel₀ hn
  change l.sign * ((l.row ᵥ* star G) ⬝ᵥ star l.row) =
    l.sign * ((l.row ᵥ* G) ⬝ᵥ star l.row)
  rw [← smul_eq_mul,← dotProduct_smul,← chir_col,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,h,← Matrix.vecMul_vecMul,l.chiral,Matrix.vecMul_smul,
    smul_dotProduct,smul_eq_mul]

theorem eval_scale (u : Slot n → ℂ) (z : ℂ) (G : Op n) :
    evalRow u (z • G) = z * evalRow u G := by
  change (u ᵥ* (z • G)) ⬝ᵥ star u = z * ((u ᵥ* G) ⬝ᵥ star u)
  rw [← Matrix.dotProduct_mulVec,Matrix.smul_mulVec_assoc,dotProduct_smul,
    Matrix.dotProduct_mulVec,smul_eq_mul]

#print axioms XuGap.Measured.Sea.chir_col
#print axioms XuGap.Measured.Sea.mate_col
#print axioms XuGap.Measured.Sea.bilinear
#print axioms XuGap.Measured.Sea.pair_diagonal
#print axioms XuGap.Measured.Sea.diagonal_adjoint
#print axioms XuGap.Measured.Sea.eval_scale

end XuGap.Measured.Sea
