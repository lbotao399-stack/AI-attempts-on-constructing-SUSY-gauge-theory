import SeaLocal.Size

/-! An unweighted bound with the comparison mass using its own divisor. -/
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
variable {x t y : ℝ} (ht : 0 < t) (u : t < y) (hy : y ≤ 1) (hx : 0 ≤ x) (h : x ≤ t)

theorem quadratic_criterion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : ∀ R : ℝ, 0 < R → a ≤ R/2*b + 1/(2*R)) : a^2 ≤ b := by
  rcases ha.eq_or_lt with e|e
  · rw [← e]
    simpa using hb
  have w := test (1/a) (by positivity)
  field_simp at w
  rw [le_div_iff₀ (by positivity)] at w
  linarith only [w]

def normalized (r : FixedRegulator) (j k : Slot r.geometry.n) (t : ℝ) (q : Spectator (bare r)) :=
  response r j k t q / (SeaZero.volume r t : ℂ)

theorem normalized_norm (r : FixedRegulator) (j k : Slot r.geometry.n) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (q : Spectator (bare r)) :
    ‖normalized r j k t q‖ = ‖response r j k t q‖ / SeaZero.volume r t := by
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (vol_positive r ht hu).le]

include ht u hy in
theorem probe_bill {e : ℝ} (budget : Budget r y e) {q : Spectator (bare r)}
    (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖normalized r j k t q‖ ≤ Real.sqrt (e / scaleD r t y) := by
  have hu := u.le.trans hy
  have p := normalizer r ht hu
  have le := SeaRatio.charge r hy budget ht.le u.le le_rfl
  have a := volume_order r ht.le u.le hy
  have he : 0 ≤ e := le_trans (sub_nonneg.mpr ((one_le_div p).mpr a)) le
  have hd := scaleD_pos r ht u
  apply Real.le_sqrt_of_sq_le
  apply quadratic_criterion (norm_nonneg _) (div_nonneg he hd.le)
  intro R hr
  rw [normalized_norm r j k ht.le hu,div_le_iff₀ p, add_mul,mul_assoc]
  apply le_trans (integral_size r j k ht hu hr bq)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (row_bill r ht u hy j).trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [sub_le_iff_le_add,div_le_iff₀ p] at le
  linarith only [le]

#print axioms XuGap.SeaLocal.quadratic_criterion
#print axioms XuGap.SeaLocal.normalized
#print axioms XuGap.SeaLocal.normalized_norm
#print axioms XuGap.SeaLocal.probe_bill

end XuGap.SeaLocal
