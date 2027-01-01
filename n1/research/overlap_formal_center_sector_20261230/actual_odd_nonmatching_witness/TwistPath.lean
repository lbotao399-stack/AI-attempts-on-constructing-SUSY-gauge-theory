import PhysicalSeed

/-! Three nonzero upper entries, oriented 01, 02 and 23. All shifts are
the first charge line of the original lattice with its four AP seams. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def pathLabel : Label := (true,true,false,false,false,true)

theorem path_table :
    fluxParity pathLabel = true ∧ integralPf pathLabel = 1 ∧
    fluxM pathLabel 0 1 = 1 ∧ fluxM pathLabel 0 2 = 1 ∧ fluxM pathLabel 2 3 = 1 ∧
    fluxM pathLabel 0 3 = 0 ∧ fluxM pathLabel 1 2 = 0 ∧ fluxM pathLabel 1 3 = 0 := by
  decide

variable {I : Type} [Fintype I] [DecidableEq I]

theorem twist_star_unit (A : Op I) (h : A ∈ unitary (Op I)) :
    star A ∈ unitary (Op I) := by
  exact ⟨by rw [star_star,h.2],by rw [star_star,h.1]⟩

/-- Remove the extra first-plane shift in direction 2. -/
def untwist (W : WilsonFrame I) : WilsonFrame I where
  T i := if i = 2 then star (W.T 1) * W.T 2 else W.T i
  gamma := W.gamma
  chir := W.chir
  shiftU i := by
    split
    · exact (unitary _).mul_mem (twist_star_unit _ (W.shiftU 1)) (W.shiftU 2)
    exact W.shiftU i
  gammaSA := W.gammaSA
  gammaSq := W.gammaSq
  cliff := W.cliff
  spins i j := by
    split
    · exact (W.spin_star i 1).mul_right (W.spins i 2)
    exact W.spins i j
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded := W.graded
  signs i := by
    split
    · exact (W.chir_star 1).mul_right (W.signs 2)
    exact W.signs i

theorem untwist_T (W : WilsonFrame I) (i : Axis) :
    (untwist W).T i = if i = 2 then star (W.T 1) * W.T 2 else W.T i := rfl

#print axioms path_table
#print axioms twist_star_unit
#print axioms untwist_T
end Actual1655.EvenFlux
