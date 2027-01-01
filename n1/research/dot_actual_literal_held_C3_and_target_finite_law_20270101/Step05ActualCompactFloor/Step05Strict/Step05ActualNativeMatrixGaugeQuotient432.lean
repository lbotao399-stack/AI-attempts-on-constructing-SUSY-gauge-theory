import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact finite complex gauge-orthogonal decomposition. It uses
the genuine injective gauge matrix, not a selected complement or
assumed inverse estimate. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix ComplexOrder
noncomputable section
variable {I J K:Type}[Fintype I][Fintype J][Fintype K][DecidableEq I][DecidableEq J][DecidableEq K]

theorem rawTopNativeMatrixGaugeProjection432(R:Matrix I J ℂ)
    (hR:∀q,R*ᵥq=0→q=0)(v:I→ℂ):
    ∃q:J→ℂ,Rᴴ*ᵥ(v-R*ᵥq)=0:=by
  let A:=Rᴴ*R
  have hA0:∀q:J→ℂ,A*ᵥq=0→q=0:=by
    intro q h
    apply hR
    have hh:star (R*ᵥq)⬝ᵥ(R*ᵥq)=0:=by
      rw [star_mulVec,←dotProduct_mulVec,Matrix.mulVec_mulVec]
      change star q⬝ᵥ(A*ᵥq)=0
      rw [h,dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hh
  have hA:Function.Injective (fun q=>A*ᵥq):=by
    intro q t h
    change A*ᵥq=A*ᵥt at h
    apply sub_eq_zero.mp
    apply hA0
    rw [Matrix.mulVec_sub,h,sub_self]
  have hu: IsUnit A:=Matrix.mulVec_injective_iff_isUnit.mp hA
  have hs:=Matrix.mulVec_surjective_iff_isUnit.mpr hu
  obtain ⟨q,hq⟩:=hs (Rᴴ*ᵥv)
  refine ⟨q,?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec]
  change Rᴴ*ᵥv-A*ᵥq=0
  rw [hq,sub_self]

theorem rawTopNativeMatrixGaugeQuotient432(R:Matrix I J ℂ)(F:Matrix K I ℂ)
    (hR:∀q,R*ᵥq=0→q=0)(hF:∀q,F*ᵥ(R*ᵥq)=0)
    (δ:ℝ)(hδ:0<δ)
    (hfloor:∀v:I→ℂ,Rᴴ*ᵥv=0→δ*‖v‖≤‖F*ᵥv‖)(v:I→ℂ):
    ∃q:J→ℂ,‖v-R*ᵥq‖≤δ⁻¹*‖F*ᵥv‖:=by
  obtain ⟨q,hq⟩:=rawTopNativeMatrixGaugeProjection432 R hR v
  refine ⟨q,?_⟩
  have h:=hfloor (v-R*ᵥq) hq
  rw [Matrix.mulVec_sub,hF,sub_zero] at h
  apply (le_inv_mul_iff₀ hδ).2
  simpa [mul_comm] using h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMatrixGaugeProjection432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMatrixGaugeQuotient432
