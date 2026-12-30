import SeaTranslations.Steps
import SeaTranslations.Symmetry

/-! The antiperiodic translation is a symmetry for all fields in the actual finite ensemble. -/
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

def translation (ν : Fin 4) : Symmetry n where
  basis := axesStep ν
  move := step ν
  compatible := axesStep_charge ν
  law := step_integral ν
  density := step_density ν
  wilson U := by
    simp only [wilsonX,wilsonLap,wilsonDiff,map_mul,map_add,map_sum,map_sub,map_neg,
      BasisMove.act_one,map_smul,axesStep_spin,BasisMove.act_star,axesStep_shift]

theorem step_forward (ν μ : Fin 4) (U : Config n) :
    (axesStep ν).actOp (forward U μ) = forward (step ν U) μ := by
  rw [forward,map_mul,axesStep_spin,axesStep_shift]
  rfl

#print axioms XuGap.SeaTranslations.translation
#print axioms XuGap.SeaTranslations.step_forward

end XuGap.SeaTranslations
