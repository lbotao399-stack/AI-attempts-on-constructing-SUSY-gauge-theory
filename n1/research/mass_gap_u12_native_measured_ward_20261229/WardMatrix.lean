import XuGap.WardMeasurement
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Matrix signs in the actual row convention

The dot product has no conjugation. C is the skew charge matrix,
with C⁻¹ = -C in the physical application. The physical direction g
is a row before D. Its deletion row is g(1-D)(-C).
-/

noncomputable section
open scoped Matrix
namespace XuGap.Measured

variable {I : Type} [Fintype I] {C : Matrix I I ℂ}

def chargePair (C : Matrix I I ℂ) (u v : I → ℂ) : ℂ := (v ᵥ* C) ⬝ᵥ u

theorem chargePair_skew (h : Cᵀ = -C) (u v : I → ℂ) :
    chargePair C u v = -chargePair C v u := by
  rw [chargePair, chargePair, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, h,
    Matrix.vecMul_neg, dotProduct_neg, dotProduct_comm]

theorem chargePair_inverse (h : Cᵀ = -C) (u v : I → ℂ) :
    chargePair C u v = (u ᵥ* (-C)) ⬝ᵥ v := by
  rw [chargePair_skew h, chargePair, Matrix.vecMul_neg, neg_dotProduct]

theorem chargePair_add (C : Matrix I I ℂ) (u v w : I → ℂ) :
    chargePair C u (v+w) = chargePair C u v + chargePair C u w := by
  rw [chargePair, chargePair, chargePair, Matrix.add_vecMul, add_dotProduct]

theorem delete_row [DecidableEq I] (C D : Matrix I I ℂ) (g : I → ℂ) :
    (g - g ᵥ* D) ᵥ* C = -(g ᵥ* ((1-D)*(-C))) := by
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_neg, neg_neg]

theorem hit_row (D : Matrix I I ℂ) (h : Cᵀ = -C) (g f r : I → ℂ) :
    chargePair C (g ᵥ* D) f + chargePair C g r =
    (g ᵥ* (D * (-C))) ⬝ᵥ f + (g ᵥ* (-C)) ⬝ᵥ r := by
  rw [chargePair_inverse h, chargePair_inverse h, Matrix.vecMul_vecMul]

#print axioms XuGap.Measured.chargePair
#print axioms XuGap.Measured.chargePair_skew
#print axioms XuGap.Measured.chargePair_inverse
#print axioms XuGap.Measured.chargePair_add
#print axioms XuGap.Measured.delete_row
#print axioms XuGap.Measured.hit_row

end XuGap.Measured
