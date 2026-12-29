import XuGap.ActualOriginalWindowGaugeCutCoercive
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {a n:Type} [Fintype a] [Fintype n] [DecidableEq a] [DecidableEq n]
/-- Fine and coarse blocks positive from the same exact original
Schur shear of the actual joint positive Hessian. -/
theorem actualWindowGaugeCutBlocks
    (A:Matrix a a ℝ) (D C:Matrix n n ℝ) (X T:Matrix a n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose) (hC:C=D-T.transpose*A*T)
    (hQ:(Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef):
    A.PosDef ∧ C.PosDef:=by
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  let W:=Matrix.fromBlocks (1:Matrix a a ℝ) T 0 (1:Matrix n n ℝ)
  let U:=Matrix.fromBlocks (1:Matrix a a ℝ) (-T) 0 (1:Matrix n n ℝ)
  let QD:=Matrix.fromBlocks A (0:Matrix a n ℝ) 0 C
  have hUW:U*W=1:=by dsimp [U,W];simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hW:Function.Injective W.mulVec:=by
    intro x y hxy
    have he:=congrArg U.mulVec hxy
    simpa only [Matrix.mulVec_mulVec,hUW,Matrix.one_mulVec] using he
  have hQW:=hQ.conjTranspose_mul_mul_same hW
  have hE:= (actualWindowGaugeChartSquare A D C X T hAT hTA hC).2
  change W.transpose*Q*W=QD at hE
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,hE] at hQW
  have hHerm:QDᴴ=QD:=hQW.1
  have hAherm:Aᴴ=A:=by
    ext i j
    exact congrFun (congrFun hHerm (Sum.inl i)) (Sum.inl j)
  have hCherm:Cᴴ=C:=by
    ext i j
    exact congrFun (congrFun hHerm (Sum.inr i)) (Sum.inr j)
  constructor
  · refine ⟨hAherm,?_⟩
    intro v hv
    have hz:(Sum.elim v (0:n→ℝ))≠0:=by
      intro he
      apply hv
      funext i
      exact congrFun he (Sum.inl i)
    have hp:=hQW.2 _ hz
    change 0<originalRealQuadratic944 QD (Sum.elim v (0:n→ℝ)) at hp
    rw [actualWindowQuadraticBlockDiag] at hp
    simpa [originalRealQuadratic944] using hp
  · refine ⟨hCherm,?_⟩
    intro v hv
    have hz:(Sum.elim (0:a→ℝ) v)≠0:=by
      intro he
      apply hv
      funext i
      exact congrFun he (Sum.inr i)
    have hp:=hQW.2 _ hz
    change 0<originalRealQuadratic944 QD (Sum.elim (0:a→ℝ) v) at hp
    rw [actualWindowQuadraticBlockDiag] at hp
    simpa [originalRealQuadratic944] using hp
#print axioms actualWindowGaugeCutBlocks
end
end XuGap
