import SeaSquare.Drift

/-! The centered rotation travels only a short distance on high modes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n : ℕ} [NeZero n] {U : Config n} {β x y t c b : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U)
variable (f k : Row n)

include a hc
theorem turn_increment (hx : 0 ≤ x) (h : x ≤ y) :
    ‖turn U f k c y - turn U f k c x‖ ≤
      (cursor c y - cursor c x) * (SeaFour.rim c * gain U f k c) := by
  have w : ‖(SeaFour.rim c : ℂ) * contactAt U f k c‖ ≤ SeaFour.rim c * gain U f k c := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rim_nn _)]
    exact mul_le_mul_of_nonneg_left (contact_bound U f k c) (rim_nn _)
  rw [SeaFour.turn,SeaFour.turn,add_sub_add_comm,← sub_mul,← sub_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr (across_falls a hc hx h)),
    Real.norm_of_nonneg (sub_nonneg.mpr (along_rises a hc hx h)),neg_sub]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (transverse_bound a hc f k)
      (sub_nonneg.mpr (across_falls a hc hx h)))
    (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr (along_rises a hc hx h)))).trans
  exact le_of_eq (by unfold cursor; ring)

theorem turn_drift (ht : 0 ≤ t) (hu : t ≤ 1) :
    PathBound t (SeaFour.rim c * gain U f k c)
      (drift c t + drift c t) (turn U f k c) := by
  refine ⟨mul_nonneg (rim_nn _) (gain_nn U f k _),
    add_nonneg (drift_nn a hc ht) (drift_nn a hc ht),
    fun _ h => turn_bound a hc f k ⟨h.1,h.2.trans hu⟩,?_⟩
  intro n q s u v
  rw [show drift c t + drift c t = cursor c t - cursor c 0 by unfold drift;ring]
  exact SeaChiral.telescope 0 _ _ _ (fun _ _ hx h _ => turn_increment a hc f k hx h)
    n q s u v

#print axioms XuGap.SeaSquare.turn_increment
#print axioms XuGap.SeaSquare.turn_drift

end XuGap.SeaSquare
