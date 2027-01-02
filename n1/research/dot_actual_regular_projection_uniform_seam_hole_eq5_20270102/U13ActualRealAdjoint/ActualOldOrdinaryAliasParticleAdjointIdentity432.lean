import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact original particle adjoint using the same real reflected
transpose matrices and Hermitian actual Gram. No inversion of a
different fitted matrix. At complex momentum the reflected
analytic representation remains separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix
set_option maxHeartbeats 1000000
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K][DecidableEq I][DecidableEq J][DecidableEq K]

theorem actualOldOrdinaryAliasParticleAdjointIdentity432(P:Matrix I I ℂ)(C:Matrix J J ℂ)
    (F:Matrix K I ℂ)(G:Matrix K J ℂ)(hP:Pᴴ=P)(hC:Cᴴ=C)
    (hF:Fᵀ=Fᴴ)(hG:Gᵀ=Gᴴ):
    let W:=F*P*Fᵀ+G*C*Gᵀ
    (C*Gᵀ*W⁻¹*F)ᴴ=Fᵀ*W⁻¹*G*C:=by
  let W:=F*P*Fᵀ+G*C*Gᵀ
  have hW:Wᴴ=W:=by
    dsimp only [W]
    rw [hF,hG]
    simp [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,hP,hC,Matrix.mul_assoc]
  change (C*Gᵀ*W⁻¹*F)ᴴ=Fᵀ*W⁻¹*G*C
  rw [hF,hG]
  simp [Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,hW,hC,Matrix.mul_assoc]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasParticleAdjointIdentity432
