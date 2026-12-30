import SeaTranslations.Clifford
import SeaTranslations.ReflectedShift

/-! Move the sites and the spins together. The longitudinal gamma and difference each change sign. -/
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

def mirror (μ : Fin 4) : BasisMove n :=
  composeMove (spin (clifford μ)) (sites (reversePerm μ))

theorem mirror_charge (μ : Fin 4) :
    PreservesCharge (mirror (n:=n) μ) := compose_charge (spin_charge _) (sites_charge _)

theorem mirror_spin (μ : Fin 4) (T : SpinM) :
    (mirror (n:=n) μ).actOp (liftSpin T) = (spin (clifford μ)).actOp (liftSpin T) := by
  rw [mirror,composition,BasisMove.act_eq _ (sites_spin _ _)]

theorem mirror_parallel (U : Config n) (μ : Fin 4) :
    (mirror μ).actOp (shift U μ) = star (shift (mirrored μ U) μ) := by
  rw [mirror,composition,flip_parallel,BasisMove.act_star,spin_shift]

theorem mirror_side (U : Config n) {μ i : Fin 4} (h : i ≠ μ) :
    (mirror μ).actOp (shift U i) = shift (mirrored μ U) i := by
  rw [mirror,composition,flip_side h,spin_shift]

theorem mirror_forward (U : Config n) {μ i : Fin 4} (h : i ≠ μ) :
    (mirror μ).actOp (forward U i) = forward (mirrored μ U) i := by
  rw [forward,map_mul,mirror_spin,spin_orthogonal h,mirror_side U h]
  rfl

#print axioms XuGap.SeaTranslations.mirror
#print axioms XuGap.SeaTranslations.mirror_charge
#print axioms XuGap.SeaTranslations.mirror_spin
#print axioms XuGap.SeaTranslations.mirror_parallel
#print axioms XuGap.SeaTranslations.mirror_side
#print axioms XuGap.SeaTranslations.mirror_forward

end XuGap.SeaTranslations
