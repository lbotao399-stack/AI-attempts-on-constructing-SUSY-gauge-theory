import SeaFour.Fan

/-! A square bound with the original measured energy and the contact term. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable (r : FixedRegulator) (U : r.gaugeConfig) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
def power (t : ℝ) :=
  SeaIsotropy.aggregate r I F t U + density r t U * massSq r I F

include ht hu in
theorem single_power (f : Row r.geometry.n) :
    (density r t U) * ∑ c ∈ spectrumRows U,
      ((SeaLocal.weight t c + 1) * component U (dual f) c)^2 ≤
      2 * (energy r t f U + density r t U * ‖col f‖^2) := by
  by_cases a : gaugeDensity r.beta U = 0
  · simp [energy,density,a]
  have e : (∑ c ∈ spectrumRows U, component U (dual f) c ^ 2) = ‖col f‖^2 :=
    (parseval U (dual f)).trans (by rw [dual_norm])
  rw [← slices_energy r ht hu f U,← e,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  rw [add_mul,one_mul,weight_component (show Active r.beta U t from ⟨a,ht,hu⟩) _ hc]
  nlinarith only [mul_nonneg (density_nn r U ht hu) (sq_nonneg
      (speed U t (dual f) c - component U (dual f) c))]

include ht hu in
theorem fan_power :
    density r t U * (∑ c ∈ spectrumRows U, fan I F U t c ^ 2) ≤ 2 * power r U I F t := by
  simp_rw [fan_sq]
  unfold power SeaIsotropy.aggregate massSq
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => single_power r U ht hu (F i)

include ht hu in
theorem power_nn : 0 ≤ power r U I F t := by
  have p := (mul_nonneg (density_nn r U ht hu)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (fan_power r U ht hu I F)
  linarith only [p]

#print axioms XuGap.SeaFour.power
#print axioms XuGap.SeaFour.single_power
#print axioms XuGap.SeaFour.fan_power
#print axioms XuGap.SeaFour.power_nn

end XuGap.SeaFour
