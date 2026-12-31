import SeaRatio.Risk

/-! A single upper bound at the top mass controls every lower pair of nodes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
variable (r : FixedRegulator) {t x y : ℝ}

def Budget (r : FixedRegulator) (t e : ℝ) : Prop :=
  SeaZero.volume r t ≤ (1+e) * SeaZero.volume r 0

variable {e : ℝ} (hu : t ≤ 1) (budget : Budget r t e)
include hu budget

theorem charge (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t) :
    SeaZero.volume r y / SeaZero.volume r x - 1 ≤ e := by
  have v := (volume_order r (hx.trans h) hy hu).trans budget
  have b : 0 ≤ 1+e := nonneg_of_mul_nonneg_left
    ((vol_positive r (hx.trans h) (hy.trans hu)).le.trans v) (volume_pos r)
  rw [sub_le_iff_le_add,add_comm e,div_le_iff₀ (vol_positive r hx (h.trans (hy.trans hu)))]
  exact v.trans (mul_le_mul_of_nonneg_left
    (volume_order r le_rfl hx (h.trans (hy.trans hu))) b)

theorem budget_fraction (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t) :
    increment r x y ≤ e / (1+e) := by
  have v := vol_positive r (hx.trans h) (hy.trans hu)
  have f := charge r hu budget hx h hy
  have u := vol_positive r hx (h.trans (hy.trans hu))
  rw [sub_le_iff_le_add,add_comm e,div_le_iff₀ u] at f
  have p : 0 < 1+e := pos_of_mul_pos_left (v.trans_le f) u.le
  unfold increment
  rw [div_le_div_iff₀ v p]
  linarith only [f]

theorem uniform_events (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t) (E : Set ℝ) :
    |(readings r y).real E - (readings r x).real E| ≤ e / (1+e) * ceiling := by
  haveI := readings_finite r x
  haveI := readings_finite r y
  exact (event_range (reading_control r hx h (hy.trans hu)) E).trans
    (mul_le_mul_of_nonneg_right (budget_fraction r hu budget hx h hy) ceiling_pos.le)

#print axioms XuGap.SeaRatio.Budget
#print axioms XuGap.SeaRatio.charge
#print axioms XuGap.SeaRatio.budget_fraction
#print axioms XuGap.SeaRatio.uniform_events

end XuGap.SeaRatio
