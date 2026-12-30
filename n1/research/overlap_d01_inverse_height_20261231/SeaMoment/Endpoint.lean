import SeaMoment.Field

/-! Transfer the bound at each fixed regulator, first for a single bounded test. -/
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
variable (r : FixedRegulator) {x y e A : ℝ} {v : ℝ → ℝ}
  (hv : Measurable v) (lo : ∀ c, 0 ≤ v c) (hi : ∀ c, v c ≤ 1)
variable (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) (mark : ∀ c, v c * c^2 ≤ A * discount c)

def allowance (r : FixedRegulator) (x y : ℝ) :=
  16 * (SeaZero.volume r y - SeaZero.volume r x) /
    ((y^2 - x^2) * (slots r * SeaZero.volume r x))

include hx h hy

theorem divisor_pos : 0 < (y^2 - x^2) * (slots r * SeaZero.volume r x) :=
  mul_pos (by nlinarith) (mul_pos (slots_pos r) (vol_positive r hx (h.le.trans hy)))

theorem allowance_nonneg : 0 ≤ allowance r x y :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (volume_order r hx h.le hy)))
    (divisor_pos r hx h hy).le

include hv lo hi mark

theorem closed_bound :
    (y^2 - x^2) * (slots r * SeaZero.volume r x * ∫ c, v c ∂readings r x) ≤
      16 * A * (SeaZero.volume r y - SeaZero.volume r x) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    have d := (tendsto_const_nhds (x := y^2)).sub (grid_limit.pow 2)
    have l := d.mul (((volume_limit r).const_mul (slots r)).mul (limit_zero r hv lo hi))
    have t := ((tendsto_const_nhds (x := SeaZero.volume r y)).sub
      (volume_limit r)).const_mul (16 * A)
    apply le_of_tendsto_of_tendsto l t
    filter_upwards [grid_limit.eventually (gt_mem_nhds h)] with j hj
    exact integrated_bound r hv lo hi (grid_pos j) (le_of_lt hj) hy mark
  exact integrated_bound r hv lo hi e h.le hy mark

theorem bounded_price :
    (∫ c, v c ∂readings r x) ≤ A * allowance r x y := by
  have t := closed_bound r hv lo hi hx h hy mark
  rw [allowance,← mul_div_assoc,le_div_iff₀ (divisor_pos r hx h hy)]
  linarith only [t]

#print axioms XuGap.SeaMoment.allowance
#print axioms XuGap.SeaMoment.divisor_pos
#print axioms XuGap.SeaMoment.allowance_nonneg
#print axioms XuGap.SeaMoment.closed_bound
#print axioms XuGap.SeaMoment.bounded_price

end XuGap.SeaMoment
