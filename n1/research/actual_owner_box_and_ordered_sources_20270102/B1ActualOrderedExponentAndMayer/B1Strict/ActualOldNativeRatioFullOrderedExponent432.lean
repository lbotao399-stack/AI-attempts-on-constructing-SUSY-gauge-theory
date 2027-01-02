import ActualOldNativeRatioOrderedExponentLimit432
import ActualOldNativeActiveComplexSum432
/-! Complete original signed ratio source exponent on the actual active
coordinate extension: all linear labels and all ordered quadratic
labels at every depth recover the same full selected precise residual.
No loss of repeated intermediate labels or replacement β→y. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851 XuGap.ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Nonempty G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioFullOrderedExponent432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(active:Finset G)(e:I≃active)(z:I→ℝ):
    let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    (∑i:I,ratioExponent A O j β g loc z (.linear i))+
      ∑i:I,∑k:I,∑'n:ℕ,∑x:G,∑p:Fin n→G,ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))=
      -β*(g:ℂ)*((zz⬝ᵥ(A*ᵥactualFullMean A O j+j):ℝ):ℂ)+
      β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance A O)⁻¹-A)*ᵥzz):ℝ):ℂ):=by
  intro loc zz
  let R:=A*ᵥactualFullMean A O j+j
  let M:Matrix G G ℝ:=(actualSymCovariance A O)⁻¹-A
  have hlin(i:I):ratioExponent A O j β g loc z (.linear i)=
      -β*(g:ℂ)*((R (loc i)):ℂ)*(z i:ℂ):=
    actualOldNativeRatioLinearExact432 A O j β g loc z i
  have hL:(∑i:I,ratioExponent A O j β g loc z (.linear i))=
      -β*(g:ℂ)*((zz⬝ᵥR:ℝ):ℂ):=by
    simp_rw [hlin]
    exact actualOldNativeActiveComplexLinearSum432 active e z R (-β*(g:ℂ))
  have hquad(i k:I):
      (∑'n:ℕ,∑x:G,∑p:Fin n→G,ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p)))=
      β*(g:ℂ)^2/2*(M (loc i) (loc k):ℂ)*(z i:ℂ)*(z k:ℂ):=
    (actualOldNativeRatioOrderedQuadraticTsum432 A O hC δ B hδ hδ1 hB hE hA j β g loc z i k).2
  have hQ:(∑i:I,∑k:I,∑'n:ℕ,∑x:G,∑p:Fin n→G,ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p)))=
      β*(g:ℂ)^2/2*((zz⬝ᵥ(M*ᵥzz):ℝ):ℂ):=by
    simp_rw [hquad]
    exact actualOldNativeActiveComplexQuadraticSum432 active e z M (β*(g:ℂ)^2/2)
  rw [hL,hQ]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioFullOrderedExponent432
