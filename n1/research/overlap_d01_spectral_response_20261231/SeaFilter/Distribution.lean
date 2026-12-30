import SeaFilter.Bounds

/-! Multiplicity and the signed trace are additive over distinct measured heights, also at repeated or zero energy. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def bulk (U : Config n) (c : ℝ) : ℝ := bell c * magnitude U c

theorem response_sum (U : Config n) (m : ℝ) :
    ∑ c ∈ spectrumRows U, response U m c = signal U m := by
  unfold response block signal
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,← Finset.mul_sum,
      spectral_partition,mul_one]

theorem bulk_sum (adm : gaugeDensity β U ≠ 0) :
    ∑ c ∈ spectrumRows U, bulk U c = signal U 1 := by
  rw [← response_sum]
  apply Finset.sum_congr rfl
  intro c _
  have ha : Active β U 1 := ⟨adm,by norm_num,le_rfl⟩
  simpa only [cost,one_pow,sub_self,zero_mul,add_zero,one_mul,bulk] using
    (block_formula ha c).symm

theorem bulk_floor (adm : gaugeDensity β U ≠ 0) (hn : 2 ≤ n) :
    (Fintype.card (Slot n) : ℝ) * rate n ≤ ∑ c ∈ spectrumRows U, bulk U c := by
  rw [bulk_sum adm]
  exact signal_floor (β:=β) ⟨adm,by norm_num,le_rfl⟩ hn

theorem bulk_bounds (adm : gaugeDensity β U ≠ 0) {c : ℝ} (hc : c ∈ spectrumRows U) :
    0 ≤ bulk U c ∧ bulk U c ≤ 57/8 * count U c := by
  have ha : Active β U 1 := ⟨adm,by norm_num,le_rfl⟩
  have e := bell_bounds (height_nonneg hc) (height_unit ha hc)
  exact ⟨mul_nonneg e.1 (magnitude_nonneg adm c),
    (mul_le_of_le_one_left (magnitude_nonneg adm c) e.2).trans (magnitude_bounds adm c).2⟩

include h in
theorem response_upper {c : ℝ} (hc : c ∈ spectrumRows U) :
    response U m c ≤ 57/2 * count U c := by
  have a := magnitude_nonneg h.1 c
  calc
    _ ≤ 4 * (1-c^2) * magnitude U c := (response_bounds h hc).2
    _ ≤ 4 * magnitude U c := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) a
    _ ≤ _ := by linarith only [(magnitude_bounds h.1 c).2]

#print axioms XuGap.SeaFilter.bulk
#print axioms XuGap.SeaFilter.response_sum
#print axioms XuGap.SeaFilter.bulk_sum
#print axioms XuGap.SeaFilter.bulk_floor
#print axioms XuGap.SeaFilter.bulk_bounds
#print axioms XuGap.SeaFilter.response_upper

end XuGap.SeaFilter
