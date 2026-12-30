import SeaFilter.Events

/-! A lower bound on the law of a measured window in the original, positive sea. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

variable {W : Set ℝ} (hW : MeasurableSet W)
include hs hW

theorem inside_integrable : Integrable (fun U => sea s U * inside U s.mass W) (links s) := by
  have hi : Integrable (fun U => (gathered s (select W) U).re) (links s) :=
    (gathered_ok hs (select_meas hW) (select_bdd W)).re
  simpa only [read_window,Complex.ofReal_re] using hi

theorem event_floor {r : ℝ} (h : ∀ U : Field s, Active s.reference.beta U s.mass →
    (Fintype.card (Slot s.reference.geometry.n) : ℝ) * r ≤ inside U s.mass W) :
    r / 8 ≤ weightOf s W := by
  apply le_of_mul_le_mul_left _ (scale_pos hs)
  rw [← event_mass hs hW]
  have hc : scale s * (r/8) =
      ((Fintype.card (Slot s.reference.geometry.n) : ℝ) * r) * s.Z.re := by
    unfold scale
    ring
  rw [hc,← sea_total,← integral_const_mul]
  apply integral_mono ((sea_integrable s).const_mul _) (inside_integrable hs hW)
  intro U
  by_cases he : sea s U = 0
  · simp [he]
  dsimp only
  rw [mul_comm _ (sea s U)]
  exact mul_le_mul_of_nonneg_left (h U (sea_active s hs he)) (sea_nonneg s hs U)

theorem retained_floor {t : ℝ} (ht : tailLevel W t) (tp : 0 ≤ t) :
    (rate s.reference.geometry.n - 57/8 * t) / 8 ≤ weightOf s W :=
  event_floor hs hW fun _ ha => inside_min ha s.reference.geometry.lower ht tp

omit hW in
theorem interior_floor : retained s.reference.geometry.n / 8 ≤ weightOf s middle :=
  event_floor hs middle_meas fun _ ha => enough_signal ha s.reference.geometry.lower

omit hW in
theorem interior_pos : 0 < weightOf s middle :=
  (div_pos (retained_pos _) (by norm_num)).trans_le (interior_floor hs)

#print axioms XuGap.SeaFilter.inside_integrable
#print axioms XuGap.SeaFilter.event_floor
#print axioms XuGap.SeaFilter.retained_floor
#print axioms XuGap.SeaFilter.interior_floor
#print axioms XuGap.SeaFilter.interior_pos

end XuGap.SeaFilter
