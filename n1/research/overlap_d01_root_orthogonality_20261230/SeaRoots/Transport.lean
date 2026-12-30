import SeaRoots.Rows

/-! Cancel the action at the endpoint and retain exactly the color of the initial site. Even a path returning to its own root is allowed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

variable {x y : Site n}

omit [NeZero n] in
theorem root_action (t : Label n) (x y : Site n) (i : Fin 4) (a : Fin 3) (A : Mat3) :
    slotRow y i a (adMatrix (twist t x) * A) = tone t (x,a) • slotRow y i a A := by
  ext j
  simp only [slotRow,Pi.smul_apply,smul_eq_mul]
  split
  · simp only [Matrix.mul_apply,twist_entry,mul_assoc,← Finset.mul_sum]
    rw [← Matrix.mul_apply,one_mul]
  · rw [mul_zero]

omit [NeZero n] in
theorem pull_scale (g : Frames n) (z : ℂ) (f : Row n) : pull g (z • f) = z • pull g f := by
  ext j
  simp only [pull,Matrix.vecMul,Pi.smul_apply,smul_eq_mul,dotProduct,mul_assoc,Finset.mul_sum]

theorem segment_root (p : Walk x y) (i : Fin 4) (a : Fin 3) :
    Rooted (x,a) (segment p i a) := by
  intro t U
  rw [← pull_scale]
  apply pull_by
  rw [segment,row_action,endpoints,adjoint_mul,adjoint_inverse,adjoint_mul,smul_mul_assoc,
    mul_assoc _ (star _),adjoint_unitaryL,mul_one,← mul_smul_comm,root_action]
  rfl

#print axioms XuGap.SeaRoots.root_action
#print axioms XuGap.SeaRoots.pull_scale
#print axioms XuGap.SeaRoots.segment_root

end XuGap.SeaRoots
