import SeaLocal.Packet

/-! Restore the gauge density before applying a passage to zero. No division by a field vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
open SeaMoment
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (hx : 0 < x) (h : x ≤ t)

include ht hu hx h

theorem field_weight (U : r.gaugeConfig) :
    weightedTV r j k x t U ≤ both r j k t U := by
  rw [both_eq,density]
  by_cases e : gaugeDensity r.beta U = 0
  · simp [weightedTV,entry_eq,e]
  have g := gauge_density_nonnegative r.beta U
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  have a := weighted_sum (show Active r.beta U x from ⟨e,hx,h.trans hu⟩)
    (show Active r.beta U t from ⟨e,ht,hu⟩) h (p x hx (h.trans hu)).le (p t ht hu).le
    (unitRow j) (unitRow k)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left a g)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [entry_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg g,mul_left_comm]

theorem field_change {R : ℝ} (hr : 0 < R) (U : r.gaugeConfig) :
    differenceTV r j k x t U ≤
      1/(2*R) * (density r t U - density r x U) +
        R/2 * rowEnergy r t j U + (t-x) * both r j k t U := by
  by_cases e : gaugeDensity r.beta U = 0
  · simp [differenceTV,entry_eq,both,rowEnergy,density,e]
  have g := gauge_density_nonnegative r.beta U
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  have a := sum_change (show Active r.beta U x from ⟨e,hx,h.trans hu⟩)
    (show Active r.beta U t from ⟨e,ht,hu⟩) h (p x hx (h.trans hu)).le (p t ht hu).le
    (unitRow j) (unitRow k) hr
  rw [unit_norm,one_pow,mul_one] at a
  apply le_trans _ ((mul_le_mul_of_nonneg_left a g).trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    rw [entry_eq,entry_eq,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg g]
  · rw [both_eq,rowEnergy]
    unfold density
    ring

#print axioms XuGap.SeaLocal.field_weight
#print axioms XuGap.SeaLocal.field_change

end XuGap.SeaLocal
