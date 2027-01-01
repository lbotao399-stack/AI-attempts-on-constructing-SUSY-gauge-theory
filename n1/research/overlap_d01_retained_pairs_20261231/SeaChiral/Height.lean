import SeaChiral.Chain

/-! A single energy at each height dominates every independently chosen pair from the recorded rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1) {c : ℝ} (hc : c ∈ spectrumRows U)

def atHeight (t c : ℝ) :=
  ∑ i ∈ I, density r t U * speed U t (dual (F i)) c ^ 2

include ht hu

theorem atHeight_total :
    ∑ c ∈ spectrumRows U, atHeight r I F U t c = SeaIsotropy.aggregate r I F t U := by
  unfold atHeight SeaIsotropy.aggregate
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => slices_energy r ht hu (F i) U

theorem atHeight_nn (c : ℝ) : 0 ≤ atHeight r I F U t c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (density_nn r U ht hu) (sq_nonneg _)

theorem atHeight_bound {v : ι → ℂ} (hv : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (c : ℝ) :
    density r t U * speed U t (dual (synthesis I F v)) c ^ 2 ≤ atHeight r I F U t c := by
  rw [atHeight,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (speed_frame I F v hv U t c) (density_nn r U ht hu)

include hc in
theorem weighted_row {v : ι → ℂ} (hv : ∑ i ∈ I, ‖v i‖^2 ≤ 1) :
    SeaLocal.weight t c ^ 2 *
      (density r t U * component U (dual (synthesis I F v)) c ^ 2) ≤ atHeight r I F U t c := by
  apply le_trans _ (atHeight_bound r I F U ht hu hv c)
  by_cases e : gaugeDensity r.beta U = 0
  · simp [density,e]
  rw [← weight_component (show Active r.beta U t from ⟨e,ht,hu⟩) _ hc]
  exact le_of_eq (by ring)

#print axioms XuGap.SeaChiral.atHeight
#print axioms XuGap.SeaChiral.atHeight_total
#print axioms XuGap.SeaChiral.atHeight_nn
#print axioms XuGap.SeaChiral.atHeight_bound
#print axioms XuGap.SeaChiral.weighted_row

end XuGap.SeaChiral
