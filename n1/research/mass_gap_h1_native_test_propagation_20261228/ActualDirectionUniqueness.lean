import XuGap.ActualDirectionMatrix
import XuGap.ActualAnalyticMatrixUniqueness
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : JointSpectrum H)
theorem actualDirectionMatrix_real_zero (j : FourMomentum) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) (hx : T.cut E x=x)
    (hTransfer : ∀ v : H, T.cut R (B (T.cut E v))=B (T.cut E v))
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,T.U (s • j) (B (T.U ((-s) • j) x))⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,T.U (s • j) (B (T.U ((-s) • j) x))⟫_ℂ=0 := by
  have h := actualEntireRealInterval_zero _ (actualDirectionAnalyticMatrix_entire T j E R he hr B x y) δ hδ
    (fun s hs hs' => by rw [actualDirectionAnalyticMatrix_real T j E R he hr B x y hx hTransfer]; exact hzero s hs hs')
  intro s
  rw [← actualDirectionAnalyticMatrix_real T j E R he hr B x y hx hTransfer,h]
  rfl

#print axioms XuGap.actualDirectionMatrix_real_zero
end XuGap
