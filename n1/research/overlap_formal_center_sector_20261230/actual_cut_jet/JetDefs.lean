import LiftTest

/-! The three columns used to probe a possible persisting kernel. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
def jetA (N : Side) (l : Label) (t : ℝ) := (rotated axes (curve N l t)).H0

def jetWave (N : Side) (l : Label) (M Q : Op SpinIdx) : Plane N :=
  Matrix.of fun r j => if r.2.2 = (0,0) then
    (normF N)⁻¹ * (Real.cos (cutPhase (sideL l) r.1) • M +
      Real.sin (cutPhase (sideL l) r.1) • Q) r.2.1 j else 0

def jetY (N : Side) (l : Label) :=
  jetWave N l (gammaOp (axisA l)) (gammaOp (axisB l))

def jetZ (N : Side) (l : Label) :=
  jetWave N l (cutG N (blockL l) * gammaOp (axisB l))
    (-(cutG N (blockL l) * gammaOp (axisA l)))

theorem basis_entry (N : Side) (l : Label) (exc : exceptional l = true)
    (x : Site N) (i : SpinIdx) (c : Slot) (j : SpinIdx) :
    cutBasis N l (x,i,c) j =
      if c = (0,2) then (normF N)⁻¹ * (1 : Op SpinIdx) i j else 0 := by
  have hp : periodicPart (effective (sideR l) (sideL l) 2) x = x := by
    funext a
    exact if_neg (by rw [show effective (sideR l) (sideL l) 2 a = false from
      (cut_effective _ (cut_spec l exc).1).1 a]; decide)
  simp only [cutBasis,fiber,column,Matrix.of_apply,mixedF,Matrix.diagonal_mul,rowPhase,
    hp,Fourier,← mul_div_assoc,frequency_unit,one_div]

#print axioms basis_entry
end Actual1655.EvenFlux
