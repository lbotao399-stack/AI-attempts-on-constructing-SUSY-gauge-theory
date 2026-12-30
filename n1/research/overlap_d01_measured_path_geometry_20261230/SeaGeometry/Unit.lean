import SeaGeometry.Roster

/-! Every transported color row is a unit vector for the counting norm on the original slots, with all seam crossings included. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots

theorem rotated_length (g : SU2) (a : Fin 3) :
    ∑ b, ‖adMatrix g a b‖^2 = 1 := by
  have h := congrArg (fun M : Mat3 => M a a) (adjoint_unitaryR g)
  change (adMatrix g * star (adMatrix g)) a a = (1:Mat3) a a at h
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro b _
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable {n : ℕ}

theorem row_square (f : Row n) :
    ‖col f‖ ^ 2 = ∑ j, ‖f j‖^2 := PiLp.norm_sq_eq_of_L2 _ (col f)

theorem slot_square (y : Site n) (i : Fin 4) (a : Fin 3) (A : Mat3) :
    ‖col (slotRow y i a A)‖ ^ 2 = ∑ b, ‖A a b‖^2 := by
  rw [row_square]
  simp only [Slot,slotRow]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single y]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro z _ hz
    simp [hz]
  · simp

variable [NeZero n]

theorem segment_unit {x y : Site n} (p : Walk x y) (i : Fin 4) (a : Fin 3) (U : Config n) :
    ‖col (segment p i a U)‖ ^ 2 = 1 := by
  rw [SeaRoots.segment,slot_square]
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,boundary_unit,one_mul,rotated_length]

theorem ray_unit (k : Label n) (p : Route k.1) (U : Config n) :
    ‖col (ray k p U)‖ ^ 2 = 1 := segment_unit _ _ _ _

#print axioms XuGap.SeaGeometry.rotated_length
#print axioms XuGap.SeaGeometry.row_square
#print axioms XuGap.SeaGeometry.slot_square
#print axioms XuGap.SeaGeometry.segment_unit
#print axioms XuGap.SeaGeometry.ray_unit

end XuGap.SeaGeometry
