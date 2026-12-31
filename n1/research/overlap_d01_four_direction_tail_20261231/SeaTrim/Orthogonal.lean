import SeaTrim.Work

/-! A uniform head dimension on every history needs no measurable choice of bases. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable (H R : ι → Row n)

def Split (k : ℕ) (U : Config n) : Prop :=
  (∀ i, F i = H i + R i) ∧ perpendicular I H R U ∧
    ∃ S, holds I H U S ∧ Module.finrank ℂ S ≤ k

section Price
variable (r : FixedRegulator) (V : r.gaugeConfig)
variable (G A B : ι → Row r.geometry.n)

theorem action_split (h : perpendicular I A B V) (z : ℂ) :
    action r I (warp A B z) V t = ‖z‖^2 * action r I A V t + action r I B V t := by
  unfold action
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [weightAt,area_warp I A B h c hc z]
  ring

theorem action_total (h : Split I G A B k V) :
    action r I G V t = action r I A V t + action r I B V t := by
  simpa only [warp_one G A B h.1,norm_one,one_pow,one_mul] using
    action_split (t:=t) I r V A B h.2.1 1

theorem action_le (h : Split I G A B k V) (z : ℂ) :
    action r I (warp A B z) V t ≤ ‖z‖^2 * action r I G V t + action r I B V t := by
  rw [action_split I r V A B h.2.1,action_total I r V G A B h]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (action_nn r V I B t)) (sq_nonneg _)) le_rfl
end Price

#print axioms XuGap.SeaTrim.Split
#print axioms XuGap.SeaTrim.action_split
#print axioms XuGap.SeaTrim.action_total
#print axioms XuGap.SeaTrim.action_le

end XuGap.SeaTrim
