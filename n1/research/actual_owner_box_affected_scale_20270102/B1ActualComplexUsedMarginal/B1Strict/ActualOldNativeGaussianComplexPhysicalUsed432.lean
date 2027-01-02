import ActualOldNativeGaussianComplexPhysicalScale432
import ActualOldNativeGaussianComplexUsedMarginal432
/-! Literal original physical β and y^-1 C^-1 density integrated
on genuine unused coordinates, no independently chosen retained
Gaussian. Signed identity first, then only absolute comparison on
exact principal C[S,S] with true modulus normalization. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianComplexPhysicalUsed432(C:Matrix I I ℝ)(hC:C.PosDef)(S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:S→ℝ):
    let e:({i:I // i∈S}⊕{i:I // i∉S})≃I:=Equiv.sumCompl (fun i:I=>i∈S)
    let D:=C.submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let Q:=y⁻¹•C⁻¹
    let P:=y⁻¹•D⁻¹
    let U:=((y/β.re)•D)⁻¹
    (∫u:{i:I // i∉S}→ℝ,
      Complex.exp (-β*(originalRealQuadratic944 Q ((Sum.elim z u)∘e.symm):ℂ)/2)/originalComplexPartition944 Q β)=
      Complex.exp (-β*(originalRealQuadratic944 P z:ℂ)/2)/originalComplexPartition944 P β ∧
    ‖Complex.exp (-β*(originalRealQuadratic944 P z:ℂ)/2)/originalComplexPartition944 P β‖=
      (‖β‖/β.re)^((Fintype.card S:ℝ)/2)*(Real.exp (-originalRealQuadratic944 U z/2)/originalGaussianPartition944 U):=by
  intro e D Q P U
  have hD:D.PosDef:=originalSelectedCovariancePD944 C hC (⟨Subtype.val,Subtype.val_injective⟩:S↪I)
  refine ⟨?_,actualOldNativeGaussianComplexComparisonDensity432 D hD y hy β hβ z⟩
  have h1(u:{i:I // i∉S}→ℝ):
      Complex.exp (-β*(originalRealQuadratic944 Q ((Sum.elim z u)∘e.symm):ℂ)/2)/originalComplexPartition944 Q β=
      Complex.exp (-(β/(y:ℂ))*(originalRealQuadratic944 C⁻¹ ((Sum.elim z u)∘e.symm):ℂ)/2)/originalComplexPartition944 C⁻¹ (β/(y:ℂ)):=
    actualOldNativeComplexGaussianPhysicalScale432 C y β _
  simp_rw [h1]
  have h:=actualOldNativeGaussianComplexUsedMarginal432 C hC S y hy β hβ z
  rw [h]
  exact (actualOldNativeComplexGaussianPhysicalScale432 D y β z).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComplexPhysicalUsed432
