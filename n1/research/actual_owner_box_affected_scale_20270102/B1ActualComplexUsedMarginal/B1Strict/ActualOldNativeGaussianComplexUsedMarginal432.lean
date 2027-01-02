import OriginalMarkedComplexSelectedMarginal944
import ActualOldNativeGaussianComplexComparisonDensity432
/-! Exact actual full-to-used Gaussian for the same selected C, at
physical β/y. The retained covariance is the principal compression
of C, never a cut of C inverse. The same physical used-coordinate
roster S occurs in the exact signed density and real comparison. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianComplexUsedMarginal432(C:Matrix I I ℝ)(hC:C.PosDef)(S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:S→ℝ):
    let e:({i:I // i∈S}⊕{i:I // i∉S})≃I:=Equiv.sumCompl (fun i:I=>i∈S)
    let b:=β/(y:ℂ)
    let D:=C.submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    (∫u:{i:I // i∉S}→ℝ,
      Complex.exp (-b*(originalRealQuadratic944 C⁻¹ ((Sum.elim z u)∘e.symm):ℂ)/2)/originalComplexPartition944 C⁻¹ b)=
      Complex.exp (-b*(originalRealQuadratic944 D⁻¹ z:ℂ)/2)/originalComplexPartition944 D⁻¹ b:=by
  intro e b D
  have hb:0<b.re:=by
    dsimp [b]
    rw [div_eq_mul_inv,←Complex.ofReal_inv]
    simp [Complex.mul_re, mul_pos hβ (inv_pos.2 hy)]
  exact originalComplexSelectedMarginal944 C hC e b hb z
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComplexUsedMarginal432
