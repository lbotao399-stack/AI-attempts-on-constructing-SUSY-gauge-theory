import XuGap.ActualOriginalWindowGaugeCoordinateMap
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {a n r:Type} [Fintype a] [Fintype n] [Fintype r] [DecidableEq n]
omit [Fintype r] [DecidableEq n] in
theorem actualWindowQuadraticBlock (A:Matrix a a ℝ) (D:Matrix n n ℝ)
    (L:Matrix a n ℝ) (M:Matrix n a ℝ) (u:a→ℝ) (B:n→ℝ):
    originalRealQuadratic944 (Matrix.fromBlocks A L M D) (Sum.elim u B)=
     u ⬝ᵥ A.mulVec u+u ⬝ᵥ L.mulVec B+
       B ⬝ᵥ M.mulVec u+B ⬝ᵥ D.mulVec B:=by
  simp [originalRealQuadratic944,Matrix.fromBlocks_mulVec,Function.comp_def,dotProduct,Fintype.sum_sum_type,mul_add,Finset.sum_add_distrib]
  ring
/-- Literal original Window (2) physical joint precision, expanded
from the same rooted predictor, original fine Kf and gradient dc.
No independently fitted covariance or action identity. -/
theorem actualWindowGaugeOriginalAction
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (dc:Matrix n r ℝ)
    (α:ℝ) (u:a→ℝ) (B:n→ℝ):
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
    let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
    originalRealQuadratic944 Q (Sum.elim u B)=
      originalRealQuadratic944 Kf u+
        α*((B-Qr.mulVec u) ⬝ᵥ (B-Qr.mulVec u))+
        (dc.transpose.mulVec B ⬝ᵥ dc.transpose.mulVec B):=by
  dsimp only
  rw [actualWindowQuadraticBlock]
  have hu:u ⬝ᵥ (Qr.transpose*Qr).mulVec u= (Qr.mulVec u) ⬝ᵥ (Qr.mulVec u):=by
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have hc:u ⬝ᵥ Qr.transpose.mulVec B=(Qr.mulVec u) ⬝ᵥ B:=by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have hb:B ⬝ᵥ (dc*dc.transpose).mulVec B=(dc.transpose.mulVec B) ⬝ᵥ (dc.transpose.mulVec B):=by
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.transpose_transpose dc,Matrix.vecMul_transpose,Matrix.transpose_transpose]
  simp only [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Matrix.neg_mulVec,
    Matrix.transpose_smul,Matrix.transpose_transpose,dotProduct_add,dotProduct_smul,dotProduct_neg,
    sub_dotProduct,dotProduct_sub,smul_eq_mul,originalRealQuadratic944,star_trivial,hu,hc,hb]
  rw [dotProduct_comm (Qr.mulVec u) B]
  ring
#print axioms actualWindowQuadraticBlock
#print axioms actualWindowGaugeOriginalAction
end
end XuGap
