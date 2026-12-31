import SeaLocal.Half

/-! Exact cutoff multiplier for the inverse-height weight. The endpoint at height zero is included. -/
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

def reach (t d : ℝ) : ℝ := Real.sqrt (t^2 + d^2 / (1-d^2))

theorem weight_inside {d t c : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hd : d^2 < 1) (hc : c^2 ≤ d^2) :
    1 ≤ reach t d * weight t c := by
  have a := sub_pos.mpr hd
  have b := sub_pos.mpr (hc.trans_lt hd)
  have p : 0 < cost t c := by
    unfold cost
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ht)
      (mul_nonneg (by nlinarith) (sq_nonneg _))
  rw [reach,weight,intensity,← Real.sqrt_mul (by positivity),Real.one_le_sqrt,
    ← mul_div_assoc,le_div_iff₀ p,one_mul,cost,add_mul,div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ a]
  linarith only [hc]

theorem reach_zero {t : ℝ} (ht : 0 ≤ t) : reach t 0 = t := by simp [reach,Real.sqrt_sq ht]

theorem reach_linear {d t : ℝ} (ht : 0 ≤ t) (hd : d^2 ≤ 1/2) :
    reach t d ≤ 2 * |d| + t := by
  have a : 0 < 1-d^2 := by linarith
  have b : d^2 / (1-d^2) ≤ 2*d^2 := by
    rw [div_le_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg d)]
  rw [reach,Real.sqrt_le_iff]
  exact ⟨by positivity, by linarith only [b,mul_nonneg (abs_nonneg d) ht,sq_abs d,sq_nonneg d]⟩

def restricted (r : FixedRegulator) (d : ℝ) (q : Spectator (bare r)) : Prop :=
  Measurable q ∧ (∀ z, ‖q z‖ ≤ 1) ∧ ∀ z, d^2 < z.2^2 → q z = 0

theorem restricted_rate {r : FixedRegulator} {q : Spectator (bare r)}
    {d t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hd : d^2 < 1) (hq : restricted r d q)
    (z : r.gaugeConfig × ℝ) :
    ‖q z‖ ≤ reach t d * weight t z.2 := by
  rcases le_or_gt (z.2^2) (d^2) with h|h
  · exact (hq.2.1 z).trans (weight_inside ht hu hd h)
  rw [hq.2.2 z h,norm_zero]
  exact mul_nonneg (Real.sqrt_nonneg _) (weight_nonneg _ _)

#print axioms XuGap.SeaLocal.reach
#print axioms XuGap.SeaLocal.weight_inside
#print axioms XuGap.SeaLocal.reach_zero
#print axioms XuGap.SeaLocal.reach_linear
#print axioms XuGap.SeaLocal.restricted
#print axioms XuGap.SeaLocal.restricted_rate

end XuGap.SeaLocal
