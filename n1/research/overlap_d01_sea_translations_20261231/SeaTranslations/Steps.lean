import SeaTranslations.Seam
import SeaTranslations.Slot

/-! Conjugating every covariant shift by the free antiperiodic shift translates the links. Parallel and transverse directions are included. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

theorem axesStep_block (ν : Fin 4) :
    (axesStep (n:=n) ν).V =
      blockShift (advancePerm ν) (fun x => spinSeam x ν • (1:FiberM)) := by
  change shift (identityConfig n) ν = _
  rw [shift_block]
  apply congrArg (blockShift (advancePerm (n:=n) ν))
  funext x
  unfold shiftFiber identityConfig
  rw [adjoint_one,fiberColor_one]

theorem axesStep_slot (ν : Fin 4) (x : Site n) (l : Fin 4) (a : Fin 3) :
    At (axesStep ν) (x,l,a) (advance x ν,l,a) := by
  rintro ⟨y,k⟩ h
  rw [axesStep_block]
  by_cases e : y = advance x ν
  · subst y
    have z : (l,a) ≠ k := fun t => h (congrArg (fun i => (advance x ν,i)) t.symm)
    simp [blockShift,advancePerm,Matrix.one_apply,z]
  simp [blockShift,advancePerm,e]

theorem axesStep_shift (U : Config n) (ν μ : Fin 4) :
    (axesStep ν).actOp (shift U μ) = shift (step ν U) μ := by
  apply BasisMove.act_eq
  rw [axesStep_block,shift_block,shift_block,blockShift_mul,blockShift_mul,advancePerm_comm ν μ]
  apply congrArg (blockShift _)
  funext x
  simp only [shiftFiber,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
  rw [mul_comm _ (spinSeam x ν),mul_comm _ (spinSeam x μ)]
  change (spinSeam x ν * spinSeam (advance x ν) μ) •
    fiberColor (adMatrix (U (advance x ν,μ))) = _
  rw [seam_exchange]
  rfl

#print axioms XuGap.SeaTranslations.axesStep_block
#print axioms XuGap.SeaTranslations.axesStep_slot
#print axioms XuGap.SeaTranslations.axesStep_shift

end XuGap.SeaTranslations
