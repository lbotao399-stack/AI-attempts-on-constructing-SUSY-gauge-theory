import ActualOldNativeActiveZeroExtension432
import Mathlib.Analysis.Complex.Exponential
/-! Finite endpoint sum conversion on a literal active subtype. The
internal coefficient matrix remains full physical G; only endpoints
are restricted. Generic algebra for the actual ordered ratio binder. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I]
theorem actualOldNativeActiveComplexLinearSum432(active:Finset G)(e:I≃active)(z:I→ℝ)(R:G→ℝ)(a:ℂ):
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    (∑i:I,a*(R (e i).val:ℂ)*(z i:ℂ))=a*((zz⬝ᵥR:ℝ):ℂ):=by
  intro zz
  calc
    _=∑i:I,a*((R (e i).val:ℂ)*(z i:ℂ)):=by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=a*(∑i:I,(R (e i).val:ℂ)*(z i:ℂ)):=by rw [Finset.mul_sum]
    _=_:=by
      congr 1
      unfold dotProduct
      change (∑i:I,(R (e i).val:ℂ)*(z i:ℂ))=((∑p:G,zz p*R p:ℝ):ℂ)
      rw [actualOldNativeActiveZeroExtensionSum432 active e z R]
      push_cast
      exact Finset.sum_congr rfl (fun i _=>by ring)

theorem actualOldNativeActiveComplexQuadraticSum432(active:Finset G)(e:I≃active)(z:I→ℝ)(M:Matrix G G ℝ)(a:ℂ):
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    (∑i:I,∑k:I,a*(M (e i).val (e k).val:ℂ)*(z i:ℂ)*(z k:ℂ))=a*((zz⬝ᵥ(M*ᵥzz):ℝ):ℂ):=by
  intro zz
  have he:zz⬝ᵥ(M*ᵥzz)=z⬝ᵥ((M.submatrix (fun i=>(e i).val) (fun i=>(e i).val))*ᵥz):=
    actualOldNativeActiveZeroExtensionQuadratic432 active e z M
  rw [he]
  unfold Matrix.mulVec dotProduct
  push_cast
  simp only [Matrix.submatrix_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveComplexLinearSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveComplexQuadraticSum432
