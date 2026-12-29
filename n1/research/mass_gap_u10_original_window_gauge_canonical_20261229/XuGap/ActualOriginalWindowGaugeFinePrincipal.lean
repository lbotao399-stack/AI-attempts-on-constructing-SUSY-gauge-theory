import XuGap.ActualOriginalWindowGaugeTransversePositive
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a n:Type} [Fintype a] [Fintype n]
/-- The original fine cut precision is positive as the fine principal
block of the original joint positive Hessian. -/
theorem actualWindowGaugeFinePrincipal
    (A:Matrix a a ℝ) (D:Matrix n n ℝ) (X:Matrix a n ℝ)
    (hQ:(Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef):
    A.PosDef:=by
  refine ⟨?_,?_⟩
  · ext i j
    exact congrFun (congrFun hQ.1 (Sum.inl i)) (Sum.inl j)
  · intro v hv
    have hz:(Sum.elim v (0:n→ℝ))≠0:=by
      intro he
      apply hv
      funext i
      exact congrFun he (Sum.inl i)
    have hp:=hQ.2 _ hz
    change 0<originalRealQuadratic944 (Matrix.fromBlocks A (-X) (-X.transpose) D) (Sum.elim v (0:n→ℝ)) at hp
    rw [actualWindowQuadraticBlock] at hp
    simpa [Matrix.mulVec_zero,originalRealQuadratic944] using hp
#print axioms actualWindowGaugeFinePrincipal
end
end XuGap
