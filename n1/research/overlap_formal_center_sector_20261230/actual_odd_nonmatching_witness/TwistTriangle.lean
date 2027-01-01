import ShearTriangle
import Transvection

/-! Cancel the opposite 03 phase against 01 without changing spin or chirality. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem untriangle_weyl (N : Side) (α : Axis → ℝ) :
    let A := (untriangle (firstLine N triangleLabel α)).T
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 0 * A 2 = q • (A 2 * A 0) ∧
    A 2 * A 3 = q • (A 3 * A 2) ∧ Commute (A 0) (A 3) ∧
    Commute (A 1) (A 2) ∧ Commute (A 1) (A 3) := by
  let A := (firstLine N triangleLabel α).T
  let q := thetaQ (fluxAngle N)
  obtain ⟨a,b,c,d,e,f⟩ := triangle_weyl N α
  refine ⟨a,b,?_,?_,e,(Commute.refl _).mul_right f⟩
  · change A 2 * (A 1 * A 3) = q • (A 1 * A 3 * A 2)
    rw [← mul_assoc,← e.eq,mul_assoc,d,mul_smul_comm,mul_assoc]
  · change A 0 * (A 1 * A 3) = A 1 * A 3 * A 0
    rw [← mul_assoc,a,smul_mul_assoc,mul_assoc,mul_assoc,c,mul_smul_comm]

#print axioms untriangle_weyl
end Actual1655.EvenFlux
