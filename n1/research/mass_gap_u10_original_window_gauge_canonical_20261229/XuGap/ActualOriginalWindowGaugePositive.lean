import XuGap.ActualOriginalWindowGaugeIndependent
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq m] in
/-- Positivity of the actual block-diagonal fine/coarse cut precision
from the two original coercive blocks. -/
theorem actualWindowGaugeDiagPositive (A:Matrix m m ℝ) (C:Matrix n n ℝ)
    (hA:A.PosDef) (hC:C.PosDef):
    (Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C).PosDef:=by
  constructor
  · change (Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C)ᴴ=_
    rw [Matrix.fromBlocks_conjTranspose,hA.1,hC.1,Matrix.conjTranspose_zero,Matrix.conjTranspose_zero]
  · intro x hx
    let a:=fun i:m=>x (Sum.inl i)
    let c:=fun i:n=>x (Sum.inr i)
    have hEq:x=Sum.elim a c:=by funext i;cases i <;> rfl
    have hSq:=originalSchurSquare944 A (0:Matrix m n ℝ) C hC a c
    simp [originalSchur944] at hSq
    change 0<originalRealQuadratic944 (Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C) x
    rw [hEq,hSq]
    by_cases ha:a=0
    · have hc:c≠0:=by
        intro hc
        apply hx
        rw [hEq,ha,hc]
        funext z
        cases z <;> rfl
      have hp:=hC.2 c hc
      have hz:=hA.posSemidef.2 a
      exact add_pos_of_nonneg_of_pos hz hp
    · exact add_pos_of_pos_of_nonneg (hA.2 a ha) (hC.posSemidef.2 c)
/-- The original joint cut Hessian is positive from the original fine
and coarse Schur cut coercivities, by its exact same shear. -/
theorem actualWindowGaugeJointPositive
    (A:Matrix m m ℝ) (D C:Matrix n n ℝ) (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T) (hA:A.PosDef) (hCp:C.PosDef):
    (Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef:=by
  let U:=Matrix.fromBlocks (1:Matrix m m ℝ) (-T) 0 (1:Matrix n n ℝ)
  let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
  let QD:=Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C
  have hWU:W*U=1:=by dsimp [U,W];simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hU:Function.Injective U.mulVec:=by
    intro x y hxy
    have he:=congrArg W.mulVec hxy
    simpa only [Matrix.mulVec_mulVec,hWU,Matrix.one_mulVec] using he
  have hp:QD.PosDef:=actualWindowGaugeDiagPositive A C hA hCp
  have hps:=hp.conjTranspose_mul_mul_same hU
  have htr:Uᴴ=Matrix.fromBlocks (1:Matrix m m ℝ) 0 (-T.transpose) (1:Matrix n n ℝ):=by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [U,Matrix.fromBlocks_transpose]
  rw [htr] at hps
  exact (actualWindowGaugeSchur A D C X T hAT hTA hC) ▸ hps
#print axioms actualWindowGaugeDiagPositive
#print axioms actualWindowGaugeJointPositive
end
end XuGap
