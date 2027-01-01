import YM.CF.Lattice.Reference
import YM.CF.Lattice.Overlap

/-! The native overlap appearing in the original filled-sea Pfaffian
is exactly the WilsonFrame overlap in model coordinates. The
chirality Fock cut is not a separate spectral approximation. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.SU YM.CF.Fock Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortNativeUpperAsGrading432 (N:Side):
    cutM (upperP N)=(1/2:ℂ) • (1+spin N Slot grading) := by
  rw [plane_diag,raising]
  have ha : ∀ A B:Op SpinIdx,spin N Slot (A+B)=spin N Slot A+spin N Slot B := by
    intro A B
    unfold spin
    rw [←jump_add]
    congr 1
    funext x
    ext i j
    simp [add_mul]
  have hs (A:Op SpinIdx)(c:ℂ):spin N Slot (c•A)=c•spin N Slot A := by
    unfold spin
    rw [←jump_smul]
    congr 1
    funext x
    ext i j
    simp [mul_assoc]
  rw [hs,ha,spin_one]

theorem actualPortNativeUpperDiff432 (N:Side):
    cutM (upperP N)-(1-cutM (upperP N))=spin N Slot grading := by
  rw [actualPortNativeUpperAsGrading432]
  module

theorem actualPortNativeDFromProjector432 {N:Side}
    (U:Bkg N)(cut:Site N):
    let B:=cutM (upperP N)
    let P:=projector (frame matter U cut).H
    B*P+(1-B)*(1-P)=(frame matter U cut).overlap := by
  dsimp only
  rw [actualPortNativeUpperAsGrading432]
  unfold projector WilsonFrame.overlap
  have hc : (frame matter U cut).chir=spin N Slot grading := rfl
  rw [hc]
  have hhalf (A:Op (Model N)):(1/2:ℝ) • A=(1/2:ℂ) • A:=by
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul] <;> norm_num
  simp only [hhalf]
  -- Both sides are the same polynomial in the grading and polarity.
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_sub,smul_smul]
  module
end
end Paper
#print axioms Paper.actualPortNativeUpperDiff432
#print axioms Paper.actualPortNativeDFromProjector432
