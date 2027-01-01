import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact original augmented occupied/empty graph normal system
on actual vector coordinates, Xc=D X U. Actual two-dimensional
coarse (1+XcYc) inverse yields unique solution for every f,g.
No independent compressed inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix
set_option maxHeartbeats 1000000
variable {I J K N:Type*}[Fintype I][Fintype J][Fintype K][Fintype N][DecidableEq N]

theorem actualOldOrdinaryAugmentedGraphVectorSolve432
    (X:Matrix J I ℂ)(U:Matrix I K ℂ)(D:Matrix N J ℂ)(Xc:Matrix N K ℂ)(Yc:Matrix K N ℂ)
    (hGraph:Xc=D*X*U)(hUnit:IsUnit (1+Xc*Yc).det)
    (f:I→ℂ)(g:N→ℂ):
    let b:=(1+Xc*Yc)⁻¹ *ᵥ (g-(D*X) *ᵥ f)
    let a:=f+(U*Yc) *ᵥ b
    a-(U*Yc)*ᵥ b=f ∧ (D*X)*ᵥ a+b=g:=by
  dsimp
  let W:=1+Xc*Yc
  let b:=W⁻¹ *ᵥ (g-(D*X) *ᵥ f)
  let a:=f+(U*Yc) *ᵥ b
  have hb:W *ᵥ b=g-(D*X) *ᵥ f:=by
    dsimp [b]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mulVec]
  change a-(U*Yc)*ᵥ b=f ∧ (D*X)*ᵥ a+b=g
  refine ⟨by dsimp [a];abel,?_⟩
  calc
    _=(D*X)*ᵥ f + W *ᵥ b:=by
      dsimp [a,W]
      rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.one_mulVec]
      rw [hGraph]
      simp only [Matrix.mul_assoc]
      abel
    _=_:=by rw [hb];abel

theorem actualOldOrdinaryAugmentedGraphVectorKernel432
    (X:Matrix J I ℂ)(U:Matrix I K ℂ)(D:Matrix N J ℂ)(Xc:Matrix N K ℂ)(Yc:Matrix K N ℂ)
    (hGraph:Xc=D*X*U)(hUnit:IsUnit (1+Xc*Yc).det)
    (a:I→ℂ)(b:N→ℂ)
    (h1:a-(U*Yc)*ᵥ b=0)(h2:(D*X)*ᵥ a+b=0):
    a=0 ∧ b=0:=by
  have ha:a=(U*Yc)*ᵥ b:=sub_eq_zero.mp h1
  have hb:(1+Xc*Yc)*ᵥ b=0:=by
    calc
      _=(D*X)*ᵥ a+b:=by
        rw [ha,hGraph,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
        abel
      _=0:=h2
  have hbc:=congrArg (fun x=>(1+Xc*Yc)⁻¹ *ᵥ x) hb
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hUnit,Matrix.one_mulVec,Matrix.mulVec_zero] at hbc
  exact ⟨by rw [ha,hbc,Matrix.mulVec_zero],hbc⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAugmentedGraphVectorSolve432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAugmentedGraphVectorKernel432
