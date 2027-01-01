import ShearForm

/-! The signed lift of 111001 reverses the 03 edge. Use 30 as
the fourth positively oriented relation in the Wilson expansion. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def triangleLabel : Label := (true,true,true,false,false,true)

theorem triangle_table :
    fluxParity triangleLabel = true ∧ integralPf triangleLabel = 1 ∧
    fluxM triangleLabel 0 1 = 1 ∧ fluxM triangleLabel 0 2 = 1 ∧
    fluxM triangleLabel 3 0 = 1 ∧ fluxM triangleLabel 2 3 = 1 ∧
    fluxM triangleLabel 1 2 = 0 ∧ fluxM triangleLabel 1 3 = 0 := by decide

theorem triangle_weyl (N : Side) (α : Axis → ℝ) :
    let A := (firstLine N triangleLabel α).T
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 0 * A 2 = q • (A 2 * A 0) ∧
    A 3 * A 0 = q • (A 0 * A 3) ∧ A 2 * A 3 = q • (A 3 * A 2) ∧
    Commute (A 1) (A 2) ∧ Commute (A 1) (A 3) := by
  obtain ⟨_,_,a,b,c,d,e,f⟩ := triangle_table
  have w := magnetic_shift N triangleLabel α (0,0)
  have q : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
    simp [cartanPhase,thetaQ,fluxAngle]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [a,q] using! w 0 1
  · simpa only [b,q] using! w 0 2
  · simpa only [c,q] using! w 3 0
  · simpa only [d,q] using! w 2 3
  · simpa [Commute,SemiconjBy,e,cartanPhase] using! w 1 2
  · simpa [Commute,SemiconjBy,f,cartanPhase] using! w 1 3

#print axioms triangle_table
#print axioms triangle_weyl
end Actual1655.EvenFlux
