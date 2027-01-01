import LevelFlow.Basis
import LevelFlow.Scale
import NativeFlow.Track

/-! Use a single coordinate norm on the actual homogeneous subspaces for all levels, periods and cutoffs. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

def coordMap (n : ℕ) := (Module.finBasis ℂ (LevelFlow.Field n)).equivFun

scoped instance fieldGroup (n : ℕ) : NormedAddCommGroup (LevelFlow.Field n) :=
  NormedAddCommGroup.induced (LevelFlow.Field n) (Fin (Module.finrank ℂ (LevelFlow.Field n)) → ℂ)
    (coordMap n).toLinearMap (coordMap n).injective

scoped instance fieldSpace (n : ℕ) : NormedSpace ℂ (LevelFlow.Field n) :=
  NormedSpace.induced ℂ (LevelFlow.Field n) (Fin (Module.finrank ℂ (LevelFlow.Field n)) → ℂ)
    (coordMap n).toLinearMap

theorem coord_norm (n : ℕ) (x : LevelFlow.Field n) : ‖x‖ = ‖coordMap n x‖ := rfl

theorem row_coord {d : ℕ} (x : Rows LevelFlow.Field Unit d) (j : Index Unit d) :
    ‖coordMap (field j) (x j)‖ ≤ ‖x‖ :=
  (coord_norm (field j) (x j)).symm.le.trans (norm_le_pi_norm x j)

end NativeBound

#print axioms NativeBound.coord_norm
#print axioms NativeBound.row_coord
