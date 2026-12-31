import SeaMoment.Bill
import SeaMoment.Extremal

/-! Strict-zero height tails and every Borel spectator of the individual link and height. -/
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
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)

variable {y e : ℝ} (hy : 0 < y) (hu : y ≤ 1) (budget : Budget r y e)

include hy hu budget

theorem zero_window (d : ℝ) {E : Set ℝ} (he : MeasurableSet E) (sub : E ⊆ small d) :
    (endpoint r).real E ≤
      d^2 / discount d * (e / (6 * (r.geometry.n:ℝ)^4 * y^2)) := by
  have w := small_window r le_rfl hy hu d he sub
  rw [at_zero] at w
  have c := cost_ceiling r le_rfl hy hu budget
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at c
  exact w.trans (mul_le_mul_of_nonneg_left c (div_nonneg (sq_nonneg _) (discount_pos d).le))

theorem raw_window (d : ℝ) {E : Set ℝ} (he : MeasurableSet E) (sub : E ⊆ small d)
    {φ : Test} (hφ : onWindow E φ) :
    ‖raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖ ≤
      d^2 / discount d * (e / (12 * (r.geometry.n:ℝ)^4 * y^2)) := by
  refine (gate_bound r p i l a b he hφ).trans ?_
  refine (div_le_div_of_nonneg_right (zero_window r hy hu budget d he sub)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_eq
  rw [mul_div_assoc,div_div]
  congr 2
  ring

#print axioms XuGap.SeaMoment.zero_window
#print axioms XuGap.SeaMoment.raw_window

end XuGap.SeaMoment
