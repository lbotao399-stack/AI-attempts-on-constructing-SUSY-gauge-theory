import TwistSigned

/-! Six nonzero upper entries and the four-edge result of changing direction 2. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def fullLabel : Label := (true,true,true,true,true,true)
def reducedLabel : Label := (true,false,true,true,true,false)

def kOffset (N : Side) : Axis → ℝ := fun i => if i = 2 then Real.pi / N.val else 0

theorem k_full_table :
    fluxParity fullLabel = true ∧ integralPf fullLabel = 1 ∧
    fluxM fullLabel 0 1 = 1 ∧ fluxM fullLabel 0 2 = 1 ∧ fluxM fullLabel 0 3 = 1 ∧
    fluxM fullLabel 1 2 = 1 ∧ fluxM fullLabel 1 3 = 1 ∧ fluxM fullLabel 2 3 = 1 := by decide

theorem k_reduced_table :
    fluxParity reducedLabel = true ∧ integralPf reducedLabel = 1 ∧
    fluxM reducedLabel 0 1 = 1 ∧ fluxM reducedLabel 0 2 = 0 ∧ fluxM reducedLabel 0 3 = 1 ∧
    fluxM reducedLabel 1 2 = 1 ∧ fluxM reducedLabel 1 3 = 1 ∧ fluxM reducedLabel 2 3 = 0 := by decide

#print axioms k_full_table
#print axioms k_reduced_table
end Actual1655.EvenFlux
