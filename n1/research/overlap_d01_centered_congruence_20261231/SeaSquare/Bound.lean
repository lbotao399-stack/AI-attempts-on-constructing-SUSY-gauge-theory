import SeaSquare.Price
import SeaSquare.Parity

/-! The excess movement of the high slots is proportional to the mass to cut ratio. -/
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
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def surcharge (d : ℕ) (t b : ℝ) := 4 + 2*(d:ℝ)*min 1 (t / b)

theorem surcharge_nn (d : ℕ) {b t : ℝ} (ht : 0 ≤ t) (hb : 0 < b) :
    0 ≤ surcharge d t b := by unfold surcharge;positivity

include ax in
theorem ticket_le {b : ℝ} (hb : 0 < b) (c : Colour U) :
    ticket x c ≤ 1 - ((high b c).toNat:ℝ) * (1 - min 1 (x/b)) := by
  by_cases h : b ≤ c.val
  · simpa [high,h] using drift_high ax.1 c.property ax.2.1.le hb h
  simpa [high,h] using drift_le ax.1 c.property ax.2.1.le

include ax in
theorem charge_le {b : ℝ} (hb : 0 < b) (p : Profile U (2*(d+2)))
    (g : 2*d ≤ SeaRoster.count (high b) p) :
    movement (ticket x) p ≤ surcharge d x b := by
  have v := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ticket_le ax hb (p i))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← Nat.cast_sum] at v
  have h : (2:ℝ)*d ≤ ↑(SeaRoster.count (high b) p) := by exact_mod_cast g
  have u := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (min_le_left 1 (x/b)))
  rw [movement,surcharge]
  apply v.trans
  push_cast
  unfold SeaRoster.count at u
  push_cast at u
  linarith only [u]

#print axioms XuGap.SeaSquare.surcharge
#print axioms XuGap.SeaSquare.surcharge_nn
#print axioms XuGap.SeaSquare.ticket_le
#print axioms XuGap.SeaSquare.charge_le

end XuGap.SeaSquare
