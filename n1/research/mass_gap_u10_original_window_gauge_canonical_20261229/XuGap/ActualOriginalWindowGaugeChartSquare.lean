import XuGap.ActualOriginalWindowGaugeSchur
namespace XuGap
noncomputable section
open Matrix
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Literal original triangular change (Z,B)↦(Z+TB,B) has determinant1;
its pullback of the same joint precision is diagonal A,C.
Hence original normalized Gaussian chart receiver may be applied
without a separately normalized conditional field. -/
theorem actualWindowGaugeChartSquare
    (A:Matrix m m ℝ) (D C:Matrix n n ℝ) (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T):
    let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
    W.det=1∧W.transpose*Matrix.fromBlocks A (-X) (-X.transpose) D*W=Matrix.fromBlocks A 0 0 C:=by
  let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
  let U:=Matrix.fromBlocks (1:Matrix m m ℝ) (-T) 0 (1:Matrix n n ℝ)
  let V:=Matrix.fromBlocks (1:Matrix m m ℝ) 0 (-T.transpose) (1:Matrix n n ℝ)
  let D0:=Matrix.fromBlocks A 0 0 C
  have hdet:W.det=1:=by
    dsimp [W]
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,mul_one]
  have hUW:U*W=1:=by dsimp [U,W];simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hWV:W.transpose*V=1:=by
    dsimp [W,V]
    simp [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hJ:V*D0*U=Matrix.fromBlocks A (-X) (-X.transpose) D:=
    actualWindowGaugeSchur A D C X T hAT hTA hC
  refine ⟨hdet,?_⟩
  change W.transpose*Matrix.fromBlocks A (-X) (-X.transpose) D*W=D0
  rw [←hJ]
  calc
    _=(W.transpose*V)*D0*(U*W):=by simp only [Matrix.mul_assoc]
    _=D0:=by rw [hWV,hUW,Matrix.one_mul,Matrix.mul_one]
#print axioms actualWindowGaugeChartSquare
end
end XuGap
