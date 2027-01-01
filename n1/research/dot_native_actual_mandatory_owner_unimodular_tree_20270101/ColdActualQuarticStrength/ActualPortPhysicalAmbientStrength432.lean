import ActualPortMarkedStrength432
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Actual raw SU2 physical strength is the restriction of a degree-four
real matrix polynomial to the defining unitary link matrices. Reverse
links are represented by exact conjugate transpose, not an arbitrary
inverse extension. The ambient map is smooth on the whole finite real
matrix space; no uniform derivative constants asserted here. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000

abbrev actualPortAmbientPhysicalLinks432(N:Side):Type:=Edge (Site (More N))→Op (Fin 2)

def actualPortAmbientPhysicalStrength432 {N:Side}(A:actualPortAmbientPhysicalLinks432 N)
    (x:Site N)(rho sigma:Fin 4)(a:Fin 3):ℂ:=
  Matrix.trace (actualPortTargetPauli432 a *
    (A (node x,rho)*A (node x+step rho,sigma)*
      star (A (node x+step sigma,rho))*star (A (node x,sigma))))/(2*Complex.I)

theorem actualPortPhysicalStrengthAmbientRebind432 {N:Side}(U:Bkg (More N))(x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) x rho sigma a=
      actualPortAmbientPhysicalStrength432 (fun e=>SU.fund (U e)) x rho sigma a:=by
  rw [actualPortMarkedStrengthGeometry432]
  unfold actualPortNativeStrengthPauli432 actualPortAmbientPhysicalStrength432
  simp only [square,travel,Step.pos_read,Step.neg_read,Step.vec_pos,Step.vec_neg,
    SU.fund_mul,SU.fund_inv,SU.fund_one,mul_one]
  rw [show node x+step rho+step sigma-step rho=node x+step sigma by abel,
    show node x+step rho+step sigma+-step rho-step sigma=node x by abel]
  simp only [mul_assoc]

theorem actualPortAmbientPhysicalStrengthSmooth432 {N:Side}(x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    ContDiff ℝ ⊤ (fun A:actualPortAmbientPhysicalLinks432 N=>actualPortAmbientPhysicalStrength432 A x rho sigma a):=by
  let E (e:Edge (Site (More N))) (i j:Fin 2) :
      actualPortAmbientPhysicalLinks432 N →ₗ[ℝ] ℂ :=
    { toFun := fun A=>A e i j
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hE (e:Edge (Site (More N))) (i j:Fin 2):
      ContDiff ℝ ⊤ (fun A:actualPortAmbientPhysicalLinks432 N=>A e i j):=
    (E e i j).toContinuousLinearMap.contDiff
  unfold actualPortAmbientPhysicalStrength432 Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.star_apply]
  apply ContDiff.div_const
  repeat' first
    | exact hE _ _ _
    | exact contDiff_const
    | exact Complex.conjCLE.contDiff.comp (hE _ _ _)
    | apply ContDiff.mul
    | apply ContDiff.sum; intro i hi
end
end Paper
#print axioms Paper.actualPortPhysicalStrengthAmbientRebind432
#print axioms Paper.actualPortAmbientPhysicalStrengthSmooth432
