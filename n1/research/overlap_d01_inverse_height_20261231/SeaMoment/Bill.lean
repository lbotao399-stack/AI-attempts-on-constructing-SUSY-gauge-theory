import SeaMoment.Moment

/-! A finite ratio of original vacuum integrals supplies a discounted inverse-square budget. -/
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
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1)

theorem slots_count (n : ℕ) :
    (Fintype.card (Slot n) : ℝ) = 12 * (n:ℝ)^4 := by
  simp [Slot,Site,Fintype.card_prod]
  ring

variable {e : ℝ} (budget : Budget r y e)
include hx h hy budget

theorem cost_ceiling :
    allowance r x y ≤ e / (6 * (r.geometry.n:ℝ)^4 * (y^2 - x^2)) := by
  rw [vacuum_form r hx h hy,slots_count]
  have d : 0 < y^2 - x^2 := by nlinarith
  calc
    _ = (SeaZero.volume r y / SeaZero.volume r x - 1) /
          (6 * (r.geometry.n:ℝ)^4 * (y^2 - x^2)) := by
        rw [show (12:ℝ) * (r.geometry.n:ℝ)^4 * (y^2 - x^2) =
          2 * (6 * (r.geometry.n:ℝ)^4 * (y^2 - x^2)) by ring]
        exact mul_div_mul_left _ _ (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right (charge r hy budget hx h.le le_rfl) (by positivity)

theorem full_cost :
    (∫ c, (c^2)⁻¹ ∂readings r x) ≤
      e / (6 * (r.geometry.n:ℝ)^4 * (y^2 - x^2)) + 3/2 * SeaRatio.ceiling :=
  (inverse_second r hx h hy).2.trans
    (add_le_add (cost_ceiling r hx h hy budget) (mul_le_mul_of_nonneg_left
      (event_ceiling r hx (h.le.trans hy) MeasurableSet.univ) (by norm_num)))

#print axioms XuGap.SeaMoment.slots_count
#print axioms XuGap.SeaMoment.cost_ceiling
#print axioms XuGap.SeaMoment.full_cost

end XuGap.SeaMoment
