import XuGap.OriginalMarkedComplexMarginal944
import XuGap.ActualOriginalWindowGaugeNormalized
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- On the original Window (3) Schur chart the exact normalized
diagonal unit-scale density is a PRODUCT of the actual Z and B
densities. Positivity from original cut/tree gap is explicit.
No ad hoc conditional normalization. -/
theorem actualWindowGaugeIndependent (A:Matrix m m ℝ) (C:Matrix n n ℝ)
    (hC:C.PosDef)
    (hQ:(Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C).PosDef)
    (x:m→ℝ) (y:n→ℝ):
    let Q:=Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C
    Complex.exp (-(originalRealQuadratic944 Q (Sum.elim x y):ℂ)/2)/originalComplexPartition944 Q 1=
      (Complex.exp (-(originalRealQuadratic944 A x:ℂ)/2)/originalComplexPartition944 A 1)*
      (Complex.exp (-(originalRealQuadratic944 C y:ℂ)/2)/originalComplexPartition944 C 1):=by
  let Q:=Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C
  have hQ':(Matrix.fromBlocks A (0:Matrix m n ℝ) (0:Matrix m n ℝ)ᴴ C).PosDef:=by simpa using hQ
  have hSchur:originalSchur944 A (0:Matrix m n ℝ) C=A:=by simp [originalSchur944]
  have hPart:=originalComplexPartitionFactor944 A (0:Matrix m n ℝ) C hC hQ' 1 (by norm_num)
  rw [hSchur] at hPart
  have hSq:=originalSchurSquare944 A (0:Matrix m n ℝ) C hC x y
  rw [hSchur] at hSq
  simp only [Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mulVec,zero_add,add_zero] at hSq hPart
  change Complex.exp (-(originalRealQuadratic944 Q (Sum.elim x y):ℂ)/2)/originalComplexPartition944 Q 1=_
  change originalComplexPartition944 Q 1=_ at hPart
  change originalRealQuadratic944 Q (Sum.elim x y)=_ at hSq
  rw [hPart,hSq]
  push_cast
  rw [show -((originalRealQuadratic944 A x:ℂ)+(originalRealQuadratic944 C y:ℂ))/2=
      -(originalRealQuadratic944 A x:ℂ)/2+ -(originalRealQuadratic944 C y:ℂ)/2 by ring,Complex.exp_add]
  ring
#print axioms actualWindowGaugeIndependent
end
end XuGap
