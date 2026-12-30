import SeaFloor.Adjacent

/-! Column energy in the original slot order and its invariance under left multiplication by a unitary. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ}

def basisCol (j : Slot n) : Vec n := col (fun i => (1 : Op n) i j)

def columnMass (A : Op n) (j : Slot n) : ℝ := ∑ i, ‖A i j‖ ^ 2

theorem basis_norm (j : Slot n) : ‖basisCol j‖ = 1 := by
  have t : ‖basisCol j‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i, ‖(1 : Op n) i j‖ ^ 2) = 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Matrix.one_apply,hij]
    · simp
  nlinarith [norm_nonneg (basisCol j)]

theorem basis_image (A : Op n) (j : Slot n) :
    act A (basisCol j) = col (fun i => A i j) := by
  change col (fun i => (A * 1) i j) = _
  rw [mul_one]

theorem column_eq (A : Op n) (j : Slot n) :
    columnMass A j = ‖act A (basisCol j)‖ ^ 2 := by
  rw [basis_image,PiLp.norm_sq_eq_of_L2]
  rfl

theorem column_id (A : Op n) (j : Slot n) (hA : star A * A = 1) :
    columnMass A j = 1 := by
  rw [column_eq,unit_length A hA,basis_norm,one_pow]

theorem column_unitary (V A : Op n) (j : Slot n) (hV : star V * V = 1) :
    columnMass (V * A) j = columnMass A j := by
  rw [column_eq,column_eq,apply_mul,unit_length V hV]

#print axioms XuGap.SeaFloor.basisCol
#print axioms XuGap.SeaFloor.columnMass
#print axioms XuGap.SeaFloor.basis_norm
#print axioms XuGap.SeaFloor.basis_image
#print axioms XuGap.SeaFloor.column_eq
#print axioms XuGap.SeaFloor.column_id
#print axioms XuGap.SeaFloor.column_unitary

end XuGap.SeaFloor
