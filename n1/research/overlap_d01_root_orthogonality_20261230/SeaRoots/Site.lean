import SeaRows.Window
import XuGap.ActualU1WilsonFrameU01

/-! Site rotations of the physical four-antiperiodic shifts. We keep the original seam and fundamental SU(2) link. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

abbrev Frames (n : ℕ) := Site n → SU2

def gauge (g : Frames n) (U : Config n) : Config n :=
  fun e => g e.1 * U e * (g (advance e.1 e.2))⁻¹

omit [NeZero n] in
def frame (g : Frames n) : Op n :=
  blockShift (Equiv.refl _) (fun x => fiberColor (adMatrix (g x)))

omit [NeZero n] in
theorem cancel_left (g : Frames n) : star (frame g) * frame g = 1 := by
  apply blockShift_unitaryL
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]

omit [NeZero n] in
theorem cancel_right (g : Frames n) : frame g * star (frame g) = 1 := by
  apply blockShift_unitaryR
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]

omit [NeZero n] in
theorem with_spin (g : Frames n) (A : SpinM) :
    frame g * liftSpin A = liftSpin A * frame g := by
  rw [frame,liftSpin_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_apply,fiber_spin_color_commute]

theorem shift_change (g : Frames n) (U : Config n) (μ : Fin 4) :
    shift (gauge g U) μ = frame g * shift U μ * star (frame g) := by
  rw [shift_block,shift_block,frame,blockShift_mul,blockShift_star,blockShift_mul]
  simp only [Equiv.trans_refl,Equiv.refl_trans,Equiv.refl_apply,Equiv.refl_symm,
    shiftFiber,gauge,adjoint_mul,adjoint_inverse,mul_smul_comm,smul_mul_assoc,
    fiberColor_star,fiberColor_mul]
  apply congrArg (blockShift (advancePerm μ))
  funext x
  simp only [shiftFiber,gauge,adjoint_mul,adjoint_inverse,advancePerm]
  rfl

#print axioms XuGap.SeaRoots.Frames
#print axioms XuGap.SeaRoots.gauge
#print axioms XuGap.SeaRoots.frame
#print axioms XuGap.SeaRoots.cancel_left
#print axioms XuGap.SeaRoots.cancel_right
#print axioms XuGap.SeaRoots.with_spin
#print axioms XuGap.SeaRoots.shift_change

end XuGap.SeaRoots
