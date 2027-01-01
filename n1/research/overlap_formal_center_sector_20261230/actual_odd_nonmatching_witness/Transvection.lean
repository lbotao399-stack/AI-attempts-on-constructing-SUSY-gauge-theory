import TwistPath

/-! A second elementary modification. This time the third spatial
direction is multiplied by a forward shift along the first. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def untriangle (W : WilsonFrame I) : WilsonFrame I where
  T i := if i = 3 then W.T 1 * W.T 3 else W.T i
  gamma := W.gamma
  chir := W.chir
  shiftU i := by
    split
    · exact (unitary _).mul_mem (W.shiftU 1) (W.shiftU 3)
    exact W.shiftU i
  gammaSA := W.gammaSA
  gammaSq := W.gammaSq
  cliff := W.cliff
  spins i j := by
    split
    · exact (W.spins i 1).mul_right (W.spins i 3)
    exact W.spins i j
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded := W.graded
  signs i := by
    split
    · exact (W.signs 1).mul_right (W.signs 3)
    exact W.signs i

theorem untriangle_T (W : WilsonFrame I) (i : Axis) :
    (untriangle W).T i = if i = 3 then W.T 1 * W.T 3 else W.T i := rfl

#print axioms untriangle_T
end Actual1655.EvenFlux
