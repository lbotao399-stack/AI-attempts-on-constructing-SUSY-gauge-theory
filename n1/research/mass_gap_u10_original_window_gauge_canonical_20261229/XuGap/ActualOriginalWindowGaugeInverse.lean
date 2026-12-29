import XuGap.ActualOriginalWindowGaugeSchur
namespace XuGap
noncomputable section
open Matrix
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Exact inverse certificate for the literal original Window (2)
joint restricted precision and (3) covariance, with actual invertible
fine block A and actual coarse block C. -/
theorem actualWindowGaugeInverse
    (A Ai:Matrix m m ℝ) (D C Ci:Matrix n n ℝ) (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T) (hAi:A*Ai=1) (hCi:C*Ci=1):
    Matrix.fromBlocks A (-X) (-X.transpose) D *
      Matrix.fromBlocks (Ai+T*Ci*T.transpose) (T*Ci) (Ci*T.transpose) Ci=1:=by
  let V:=Matrix.fromBlocks (1:Matrix m m ℝ) 0 (-T.transpose) (1:Matrix n n ℝ)
  let D0:=Matrix.fromBlocks A 0 0 C
  let U:=Matrix.fromBlocks (1:Matrix m m ℝ) (-T) 0 (1:Matrix n n ℝ)
  let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
  let D1:=Matrix.fromBlocks Ai 0 0 Ci
  let Z:=Matrix.fromBlocks (1:Matrix m m ℝ) 0 T.transpose (1:Matrix n n ℝ)
  have hUW:U*W=1:=by
    dsimp [U,W]
    simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hVZ:V*Z=1:=by
    dsimp [V,Z]
    simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hDD:D0*D1=1:=by
    dsimp [D0,D1]
    simp [Matrix.fromBlocks_multiply,hAi,hCi,Matrix.fromBlocks_one]
  have hJ:V*D0*U=Matrix.fromBlocks A (-X) (-X.transpose) D:=
    actualWindowGaugeSchur A D C X T hAT hTA hC
  have hI:W*D1*Z=Matrix.fromBlocks (Ai+T*Ci*T.transpose) (T*Ci) (Ci*T.transpose) Ci:=
    actualWindowGaugeCovariance Ai Ci T
  rw [←hJ,←hI]
  calc
    _=V*D0*(U*W)*D1*Z:=by simp only [Matrix.mul_assoc]
    _=V*(D0*D1)*Z:=by rw [hUW,Matrix.mul_one];simp only [Matrix.mul_assoc]
    _=1:=by rw [hDD,Matrix.mul_one,hVZ]
#print axioms actualWindowGaugeInverse
end
end XuGap
