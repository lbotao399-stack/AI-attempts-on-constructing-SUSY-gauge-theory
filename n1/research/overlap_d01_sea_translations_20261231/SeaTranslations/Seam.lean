import SeaTranslations.Law
import SeaTranslations.Orientation

/-! A one-step translation on slots uses the antiperiodic free shift. The two paths around a plaquette pick up the same seam factor. -/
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

def axesStep (ν : Fin 4) : BasisMove n :=
  ⟨shift (identityConfig n) ν,actual_shift_unitaryL _ _,actual_shift_unitaryR _ _⟩

theorem axesStep_spin (ν : Fin 4) (A : SpinM) :
    (axesStep (n:=n) ν).actOp (liftSpin A) = liftSpin A :=
  BasisMove.act_eq _ (liftSpin_shift_commute A (identityConfig n) ν).eq.symm

theorem axesStep_real (ν : Fin 4) :
    (star (axesStep (n:=n) ν).V)ᵀ = (axesStep ν).V := by
  change (shift (identityConfig n) ν).map star = shift (identityConfig n) ν
  ext i j
  simp [shift,spinSeam,apply_ite (starRingEnd ℂ)]

theorem axesStep_charge (ν : Fin 4) :
    PreservesCharge (axesStep (n:=n) ν) := by
  rw [PreservesCharge,axesStep_real,charge]
  exact (liftSpin_shift_commute chargeSpin (identityConfig n) ν).eq.symm

theorem seam_exchange (x : Site n) (ν μ : Fin 4) :
    spinSeam x ν * spinSeam (advance x ν) μ =
      spinSeam x μ * spinSeam (advance x μ) ν := by
  by_cases h : ν = μ
  · rw [h]
  rw [seam_other x ν μ h,seam_other x μ ν (Ne.symm h),mul_comm]

#print axioms XuGap.SeaTranslations.axesStep
#print axioms XuGap.SeaTranslations.axesStep_spin
#print axioms XuGap.SeaTranslations.axesStep_real
#print axioms XuGap.SeaTranslations.axesStep_charge
#print axioms XuGap.SeaTranslations.seam_exchange

end XuGap.SeaTranslations
