import XuGap.ActualOriginalWindowGaugeChartSquare
import XuGap.OriginalTreeSliceGaussianChart944
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Actual original Window (2)(3) normalized measure transfer on the
same literal unit-scale joint Gaussian. The triangular root change
is actual W(Z,B)=(Z+TB,B), determinant one. This uses the exact
common real coordinate Gaussian chart proof, not an independent law. -/
theorem actualWindowGaugeNormalizedChart
    (A:Matrix m m ℝ) (D C:Matrix n n ℝ) (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T)
    (f:((m⊕n)→ℝ)→ℂ) (hf:Measurable f):
    let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
    let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
    let QD:=Matrix.fromBlocks A 0 0 C
    (∫ z:(m⊕n)→ℝ,f (W.toLin' z)*Complex.exp (-(originalRealQuadratic944 QD z:ℂ)/2))/
      originalComplexPartition944 QD 1 =
    (∫ z:(m⊕n)→ℝ,f z*Complex.exp (-(originalRealQuadratic944 Q z:ℂ)/2))/
      originalComplexPartition944 Q 1:=by
  let W:=Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  let QD:=Matrix.fromBlocks A 0 0 C
  obtain ⟨hdet,hQ⟩:=actualWindowGaugeChartSquare A D C X T hAT hTA hC
  have hdet':W.det≠0:=by change W.det=1 at hdet;rw [hdet];norm_num
  have hstar:star W=W.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial W
  have hQ':star W*Q*W=QD:=by rw [hstar];exact hQ
  have h:=originalTreeSliceNormalized944 Q W hdet' 1 f hf
  rw [hQ'] at h
  simpa only [neg_mul,one_mul] using h
#print axioms actualWindowGaugeNormalizedChart
end
end XuGap
