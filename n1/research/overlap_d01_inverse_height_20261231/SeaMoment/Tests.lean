import SeaMoment.Polynomial
import SeaMoment.Pencil

/-! Compare a weighted height response with the first coefficient of the original vacuum increment. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def total (U : Config n) (x : ℝ) (v : ℝ → ℝ) :=
  ∑ c ∈ spectrumRows U, v c * SeaFilter.response U x c

include ax in
theorem response_fee (hc : c ∈ spectrumRows U) :
    discount c * SeaFilter.response U x c ≤ 16 * c^2 * fee U x c := by
  by_cases z : c = 0
  · simp [z,(ends ax).1]
  apply le_of_mul_le_mul_left _ (cost_pos ax c)
  rw [mul_left_comm,block_formula ax,fee,if_neg z]
  have u := mul_le_mul_of_nonneg_left (discounted_magnitude ax.1 hc)
    (bell_bounds (height_nonneg hc) (height_unit ax hc)).1
  rw [mul_left_comm (discount c)]
  apply le_trans u
  have p := cost_pos ax c
  unfold bell
  apply le_of_eq
  rw [mul_left_comm (cost x c),mul_left_comm (cost x c),
    mul_div_cancel₀ _ p.ne']
  ring

include ax in
theorem total_fee {v : ℝ → ℝ} {A : ℝ} (hv : ∀ c, 0 ≤ v c)
    (mark : ∀ c, v c * c^2 ≤ A * discount c) :
    total U x v ≤ 16 * A * allFees U x := by
  rw [allFees, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  apply le_of_mul_le_mul_left _ (discount_pos c)
  rw [mul_left_comm (discount c)]
  calc
    _ ≤ v c * (16 * c^2 * fee U x c) :=
      mul_le_mul_of_nonneg_left (response_fee ax hc) (hv c)
    _ = 16 * (v c * c^2) * fee U x c := by ring
    _ ≤ 16 * (A * discount c) * fee U x c := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mark c) (by norm_num)) (fee_nonneg ax hc)
    _ = _ := by ring

include ax h px py in
theorem marked_bound {v : ℝ → ℝ} {A : ℝ} (hv : ∀ c, 0 ≤ v c)
    (mark : ∀ c, v c * c^2 ≤ A * discount c) :
    (y^2-x^2) * ((vacuum U x).re * total U x v) ≤
      16 * A * ((vacuum U y).re - (vacuum U x).re) := by
  have a : 0 ≤ A := nonneg_of_mul_nonneg_left ((mul_nonneg (hv 0) (sq_nonneg _)).trans (mark 0)) (discount_pos 0)
  calc
    _ ≤ (y^2-x^2) * ((vacuum U x).re * (16 * A * allFees U x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (total_fee ax hv mark) px)
          (delta_pos ax h)
    _ = 16*A * ((y^2-x^2) * ((vacuum U x).re * allFees U x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_bound ax h px py) (by positivity)

#print axioms XuGap.SeaMoment.total
#print axioms XuGap.SeaMoment.response_fee
#print axioms XuGap.SeaMoment.total_fee
#print axioms XuGap.SeaMoment.marked_bound

end XuGap.SeaMoment
