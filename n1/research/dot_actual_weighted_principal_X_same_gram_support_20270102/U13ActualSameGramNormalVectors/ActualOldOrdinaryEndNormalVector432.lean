import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact actual Gram-derived K,T act by restricted normal equations
on vectors, true supplied same reflected transposes, no new inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix
set_option maxHeartbeats 1000000
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K][DecidableEq I][DecidableEq J][DecidableEq K]

theorem actualOldOrdinaryEndNormalVector432
    (P:Matrix I I ℂ)(C:Matrix J J ℂ)(F:Matrix K I ℂ)(Fr:Matrix I K ℂ)
    (G:Matrix K J ℂ)(Gr:Matrix J K ℂ)
    (hP:P*P=P)(hC:C*C=C)(hdet:IsUnit (F*P*Fr+G*C*Gr).det)(x:K→ℂ):
    let W:=F*P*Fr+G*C*Gr
    let u:=(P*Fr*W⁻¹)*ᵥx
    let v:=(C*Gr*W⁻¹)*ᵥx
    P*ᵥu=u ∧ C*ᵥv=v ∧ F*ᵥu+G*ᵥv=x:=by
  let W:=F*P*Fr+G*C*Gr
  let u:=(P*Fr*W⁻¹)*ᵥx
  let v:=(C*Gr*W⁻¹)*ᵥx
  change P*ᵥu=u ∧ C*ᵥv=v ∧ F*ᵥu+G*ᵥv=x
  constructor
  · dsimp [u];rw [Matrix.mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,hP]
  constructor
  · dsimp [v];rw [Matrix.mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,hC]
  calc
    _=(F*(P*Fr*W⁻¹)+G*(C*Gr*W⁻¹))*ᵥx:=by dsimp [u,v];rw [Matrix.add_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    _=(W*W⁻¹)*ᵥx:=by dsimp [W]; simp [Matrix.add_mul,Matrix.mul_assoc]
    _=x:=by rw [Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryEndNormalVector432
