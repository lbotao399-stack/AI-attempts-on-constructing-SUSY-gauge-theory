import SeaMoment.Scale

/-! The two factors of the comparison mass cancel with the physical site count and the source estimate. -/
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
variable (r : FixedRegulator) {t K w : ℝ}

variable (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
  (hu : probeMass r t ≤ 1) (hc : Budget r (probeMass r t) (costAt K w t))
include hu hc

theorem application (d : ℝ) {E : Set ℝ} (he : MeasurableSet E) (sub : E ⊆ small d)
    {φ : Test} (hφ : onWindow E φ) :
    ‖raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖ ≤
      d^2 / discount d * (K * (1 + w * Real.exp (2*t)) / (12 * (periodOf r)^4)) := by
  rw [← period_formula]
  exact raw_window r p i l a b (probe_pos r t) hu hc d he sub hφ

theorem lattice_window (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*t))
    {d : ℝ} (hd : d^2 ≤ 1/3)
    {E : Set ℝ} (he : MeasurableSet E) (sub : E ⊆ small d)
    {φ : Test} (hφ : onWindow E φ) :
    ‖raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖ ≤
      d^2 * K / (3 * (periodOf r)^4) := by
  have hi : w * Real.exp (2*t) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans
    rw [← Real.exp_add,show -2*t+2*t = 0 by ring,Real.exp_zero]
  have hq : 1/2 ≤ discount d :=
    le_trans (by linarith only [hd]) (le_max_right _ _)
  have u : d^2 / discount d ≤ d^2 * 2 := by
    rw [div_le_iff₀ (discount_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg d)]
  have g := period_pos r
  refine (application r p i l a b hu hc d he sub hφ).trans ?_
  calc
    _ ≤ d^2 / discount d * (K * 2 / (12 * (periodOf r)^4)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hK) (by positivity))
          (div_nonneg (sq_nonneg _) (discount_pos _).le)
    _ ≤ d^2 * 2 * (K * 2 / (12 * (periodOf r)^4)) :=
      mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [← mul_div_assoc]; field_simp; ring

#print axioms XuGap.SeaMoment.application
#print axioms XuGap.SeaMoment.lattice_window

end XuGap.SeaMoment
