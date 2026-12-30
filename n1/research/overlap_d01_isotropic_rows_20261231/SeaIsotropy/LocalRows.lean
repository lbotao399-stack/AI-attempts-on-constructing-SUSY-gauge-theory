import SeaIsotropy.Test
import SeaIsotropy.Support
import SeaIsotropy.Radius

/-! A deterministic unit left row, or a field-dependent row with deterministic support. No localization on the other row. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
open SeaLocal
variable (r : FixedRegulator) (f k : Family (bare r)) (q : Spectator (bare r))
variable {x z y L e : ℝ} (hy : 0 < y) (hu : y ≤ 1) (b : Budget r y e) (hx : x ∈ Set.Icc 0 (y/2)) (hz : z ∈ Set.Icc 0 (y/2))
variable (mf : Measurable f) (hf : ∀ U, ‖col (f U)‖ ≤ 1) (mk : Measurable k) (bk : ∀ U, ‖col (k U)‖ ≤ 1)
    (mq : Measurable q) (bq : ∀ w, ‖q w‖ ≤ 1)

include hy hu b hx hz mk bk mq bq in
theorem deterministic (v : Row r.geometry.n) (hv : ‖col v‖ ≤ 1) :
    ‖reading r (fun _ => v) k q z - reading r (fun _ => v) k q x‖ ≤
      e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) := by
  obtain ⟨i,c,h⟩ := fixed_majorant r (half_pos hy) (half_lt_self hy) hu b
    (radius_pos r hy) (radius_sq r y).le v hv
  apply (test_bound r (fun _ => v) k q hx hz measurable_const (fun _ => hv) mk bk mq bq i h).trans
  simpa only [splitRadius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using c

include hy hu b hx hz mf hf mk bk mq bq in
theorem supported (I : Finset (Slot r.geometry.n)) (hi : ∀ U, Confined I (f U))
    (hp : 0 < L) (hd : (I.card:ℝ) ≤ L^2) :
    ‖reading r f k q z - reading r f k q x‖ ≤
      L*e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) := by
  have hR := radius_budget r y hp hd
  rw [← slot_mass r I] at hR
  obtain ⟨i,c,h⟩ := frame_majorant r (half_pos hy) (half_lt_self hy) hu b
    (div_pos (radius_pos r hy) hp) I unitRow hR
  rw [radius_cost] at c
  apply le_trans _ c
  apply test_bound r f k q hx hz mf hf mk bk mq bq i
  intro U p
  have q' := h U p (fun _ => f U) (fun _ _ => restricted_sq I (hf U))
  simp only [recover (hi U)] at q'
  exact q'

#print axioms XuGap.SeaIsotropy.deterministic
#print axioms XuGap.SeaIsotropy.supported

end XuGap.SeaIsotropy
