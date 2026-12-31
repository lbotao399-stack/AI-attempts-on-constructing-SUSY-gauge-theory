import SeaMoment.Endpoint
import SeaMoment.Truncate

/-! All nonnegative Borel tests of at most inverse-square growth, with one common bound. -/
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
variable (r : FixedRegulator) {x y A : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1)
  {v : ℝ → ℝ} (hv : Measurable v) (lo : ∀ c, 0 ≤ v c) (mark : ∀ c, v c * c^2 ≤ A * discount c)

include hx h hy hv lo mark

theorem scaled_price (k : ℝ) (hk : 0 < k) (b : ∀ c, v c ≤ k) :
    (∫ c, v c ∂readings r x) ≤ A * allowance r x y := by
  let w (c : ℝ) := v c / k
  have m : Measurable w := hv.div_const _
  have p (c) : 0 ≤ w c := div_nonneg (lo _) hk.le
  have u (c) : w c ≤ 1 := (div_le_one hk).mpr (b c)
  have a (c) : w c * c^2 ≤ A / k * discount c := by
    rw [show w c = v c / k from rfl,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mark c) hk.le
  have t := bounded_price r m p u hx h hy a
  unfold w at t
  rw [integral_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hk] at t
  exact t

theorem all_prices :
    Integrable v (readings r x) ∧
      (∫ c, v c ∂readings r x) ≤ A * allowance r x y := by
  haveI := readings_finite r x
  have a : 0 ≤ A := nonneg_of_mul_nonneg_left ((mul_nonneg (lo 0) (sq_nonneg _)).trans (mark 0)) (discount_pos 0)
  apply clip_integral hv lo (mul_nonneg a (allowance_nonneg r hx h hy))
  intro k
  have m (c : ℝ) : clipAt v k c * c^2 ≤ A * discount c :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (mark c)
  exact scaled_price r hx h hy (clip_measurable hv k) (clip_nonneg lo k) m
    (k+1) (by positivity) (fun _ => min_le_right _ _)

#print axioms XuGap.SeaMoment.scaled_price
#print axioms XuGap.SeaMoment.all_prices

end XuGap.SeaMoment
