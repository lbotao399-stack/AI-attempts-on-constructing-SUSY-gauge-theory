import SeaMoment.Exact
import SeaMoment.Growth

/-! The single fixed sign tag detects exponential growth on the common divisor, even in the middle band. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu

theorem lift_upper {E : Set ℝ} (he : MeasurableSet E) :
    gapOf r t E ≤ (SeaZero.volume r t / SeaZero.volume r 0 - 1) * (SeaRatio.ceiling / 2) := by
  have s := (unnormalized r le_rfl ht.le hu he).2
  have h := volume_pos r
  rw [at_zero] at s
  unfold gapOf
  apply le_of_mul_le_mul_left _ h
  have v : SeaZero.volume r 0 * (SeaZero.volume r t / SeaZero.volume r 0) = SeaZero.volume r t :=
    mul_div_cancel₀ _ h.ne'
  rw [← mul_div_assoc,mul_sub,← mul_assoc,v,← mul_assoc,mul_sub,v,mul_one]
  linarith only [s]

theorem signal_floor_gate {E : Set ℝ} (he : MeasurableSet E) {K : ℝ}
    (hk : 0 ≤ K) (hp : K ≤ (readings r t).real E) :
    Real.exp (floorCost r.geometry.n 0 t) * (K/2) - SeaRatio.ceiling/2 ≤
      liftCost r p i l a b ht hu (bestGate a b E) := by
  have g := (le_div_iff₀ (volume_pos r)).mpr (growth r le_rfl ht hu)
  have h := event_ceiling r (t:=0) le_rfl zero_le_one he
  rw [at_zero] at h
  rw [original_exact r p i l a b ht hu he,gapOf]
  linarith only [h,mul_le_mul g hp hk ((Real.exp_pos _).le.trans g)]

theorem sign_obstruction :
    Real.exp (floorCost r.geometry.n 0 t) * (SeaHopping.rate r.geometry.n / 16) -
      SeaRatio.ceiling/2 ≤ liftCost r p i l a b ht hu (bestGate a b Set.univ) := by
  rw [show SeaHopping.rate r.geometry.n / 16 = SeaHopping.rate r.geometry.n / 8 / 2 by ring]
  apply signal_floor_gate r p i l a b ht hu MeasurableSet.univ
    (div_nonneg (rate_pos _).le (by norm_num))
  rw [readings,dif_pos ⟨ht,hu⟩,height_total (tuned_rho r t ht hu)]
  exact uniform_amplitude (tuned_rho r t ht hu)

theorem middle_obstruction :
    Real.exp (floorCost r.geometry.n 0 t) * (retained r.geometry.n / 16) -
      SeaRatio.ceiling/2 ≤ liftCost r p i l a b ht hu (bestGate a b middle) := by
  rw [show retained r.geometry.n / 16 = retained r.geometry.n / 8 / 2 by ring]
  apply signal_floor_gate r p i l a b ht hu middle_meas
  · unfold retained; split <;> norm_num
  rw [readings,dif_pos ⟨ht,hu⟩]
  exact middle_mass (tuned_rho r t ht hu)

#print axioms XuGap.SeaMoment.lift_upper
#print axioms XuGap.SeaMoment.signal_floor_gate
#print axioms XuGap.SeaMoment.sign_obstruction
#print axioms XuGap.SeaMoment.middle_obstruction

end XuGap.SeaMoment
