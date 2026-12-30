import SeaIsotropy.Synthesis
import SeaIsotropy.Adaptive

/-! A Hilbert space frame cost, independent of the number of available height-wise choices and of their measurability. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def aggregate (t : ℝ) (U : r.gaugeConfig) := ∑ i ∈ I, energy r t (F i) U

def massSq := ∑ i ∈ I, ‖col (F i)‖^2

include ht hu

theorem aggregate_bound (U : r.gaugeConfig) (a : ℝ → ι → ℂ)
    (q : ∀ c ∈ spectrumRows U, ∑ i ∈ I, ‖a c i‖^2 ≤ 1) :
    bill r t U (fun c => synthesis I F (a c)) ≤ aggregate r I F t U := by
  unfold bill aggregate
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc =>
    mul_le_mul_of_nonneg_left (speed_frame I F (a c) (q c hc) U t c) (density_nn r U ht hu)))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => slices_energy r ht hu (F i) U)

theorem aggregate_integrable :
    Integrable (aggregate r I F t) (linkMeasure r.geometry.n) :=
  integrable_finset_sum I (fun i _ => energy_integrable r ht hu (F i))

theorem aggregate_total (j : Slot r.geometry.n) :
    (∫ U, aggregate r I F t U ∂linkMeasure r.geometry.n) = massSq r I F * ledger r t j := by
  unfold aggregate massSq
  rw [integral_finset_sum I (fun i _ => energy_integrable r ht hu (F i)),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => integrate_energy r ht hu (F i) j

#print axioms XuGap.SeaIsotropy.aggregate
#print axioms XuGap.SeaIsotropy.massSq
#print axioms XuGap.SeaIsotropy.aggregate_bound
#print axioms XuGap.SeaIsotropy.aggregate_integrable
#print axioms XuGap.SeaIsotropy.aggregate_total

end XuGap.SeaIsotropy
