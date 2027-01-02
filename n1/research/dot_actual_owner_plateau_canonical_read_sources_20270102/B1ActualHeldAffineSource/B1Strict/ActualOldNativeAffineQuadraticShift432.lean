import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
/-! Literal finite quadratic change around a fixed actual affine mean.
No assumption that the local window mean solves the full equation:
its true residual Gμ+j remains in the linear term. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G]
theorem actualOldNativeAffineQuadraticShift432(A:Matrix G G ℝ)(hA:Aᵀ=A)(j μ z:G→ℝ)(g:ℝ):
    (((μ+g•z)⬝ᵥ(A*ᵥ(μ+g•z)))/2+j⬝ᵥ(μ+g•z))-
      ((μ⬝ᵥ(A*ᵥμ))/2+j⬝ᵥμ)=
      g*(z⬝ᵥ(A*ᵥμ+j))+g^2/2*(z⬝ᵥ(A*ᵥz)):=by
  have hsym:μ⬝ᵥ(A*ᵥz)=z⬝ᵥ(A*ᵥμ):=by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hA,dotProduct_comm]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,hsym]
  rw [dotProduct_comm j z]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineQuadraticShift432
