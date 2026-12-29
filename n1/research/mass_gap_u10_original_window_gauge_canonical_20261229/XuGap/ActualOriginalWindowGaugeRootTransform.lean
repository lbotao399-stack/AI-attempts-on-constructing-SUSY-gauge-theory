import XuGap.ActualOriginalWindowGaugeRootChart
import XuGap.ActualOriginalWindowGaussianCovariance
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {m n r:Type} [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n] [DecidableEq r]
/-- Literal second original Window (4) chart on transverse fine and
root-coarse coordinates (v,B,f)↦(v,B−Qr v−dc f,dc^T B). -/
def actualWindowRootTransform (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ):Matrix (m⊕(n⊕r)) (m⊕(n⊕r)) ℝ:=
  Matrix.fromBlocks (1:Matrix m m ℝ) 0
    (fun i j=>Sum.elim (fun k=> -Qr k j) (fun _=>0) i)
    (Matrix.fromBlocks (1:Matrix n n ℝ) (-dc) dc.transpose 0)
omit [DecidableEq r] in
theorem actualWindowRootTransform_read (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ)
    (v:m→ℝ) (B:n→ℝ) (f:r→ℝ):
    (actualWindowRootTransform Qr dc).mulVec (Sum.elim v (Sum.elim B f))=
      Sum.elim v (Sum.elim (B-Qr.mulVec v-dc.mulVec f) (dc.transpose.mulVec B)):=by
  unfold actualWindowRootTransform
  rw [Matrix.fromBlocks_mulVec]
  ext i
  rcases i with i|i
  · simp [Function.comp_def]
  · rcases i with j|j
    · simp [Matrix.fromBlocks_mulVec,Matrix.mulVec, dotProduct,Function.comp_def,Finset.sum_neg_distrib]
      ring
    · simp [Matrix.fromBlocks_mulVec,Matrix.mulVec,dotProduct,Function.comp_def]
/-- Actual coarse cut Laplacian inverse supplies invertibility of the
whole literal chart, with no fitted coordinate covariance. -/
theorem actualWindowRootTransform_injective (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1):
    Function.Injective (actualWindowRootTransform Qr dc).mulVec:=by
  intro x y hxy
  let v:=x ∘ Sum.inl
  let B:=x ∘ Sum.inr ∘ Sum.inl
  let f:=x ∘ Sum.inr ∘ Sum.inr
  let v':=y ∘ Sum.inl
  let B':=y ∘ Sum.inr ∘ Sum.inl
  let f':=y ∘ Sum.inr ∘ Sum.inr
  have hx:x=Sum.elim v (Sum.elim B f):=by funext i; rcases i with i|(i|i)<;>rfl
  have hy:y=Sum.elim v' (Sum.elim B' f'):=by funext i; rcases i with i|(i|i)<;>rfl
  rw [hx,hy,actualWindowRootTransform_read,actualWindowRootTransform_read] at hxy
  have hv:v=v':=by funext i; exact congrFun hxy (Sum.inl i)
  have hB:B-Qr.mulVec v-dc.mulVec f=B'-Qr.mulVec v'-dc.mulVec f':=by
    funext i;exact congrFun hxy (Sum.inr (Sum.inl i))
  have hf:dc.transpose.mulVec B=dc.transpose.mulVec B':=by
    funext i;exact congrFun hxy (Sum.inr (Sum.inr i))
  obtain ⟨hfl,hBl⟩:=actualWindowRootChartLeft dc Qr Li hLi v B f
  obtain ⟨hfr,hBr⟩:=actualWindowRootChartLeft dc Qr Li hLi v' B' f'
  rw [hB,hf,hv] at hfl hBl
  rw [hfr] at hfl
  rw [hBr] at hBl
  rw [hx,hy,hv,hfl.symm,hBl.symm]
theorem actualWindowRootTransform_det (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1):
    (actualWindowRootTransform Qr dc).det≠0:=by
  have h:=Matrix.mulVec_injective_iff_isUnit.mp (actualWindowRootTransform_injective Qr dc Li hLi)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
#print axioms actualWindowRootTransform_read
#print axioms actualWindowRootTransform_injective
#print axioms actualWindowRootTransform_det
end
end XuGap
