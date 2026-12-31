import SeaRoster.Polynomials

/-! Taking absolute values inside the matching sum is used at positive mass only. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
def absolute (B : α → α → γ → γ → ℂ) (u v : α) (c e : γ) := ‖B u v c e‖

theorem absolute_nn (B : α → α → γ → γ → ℂ) (u v : α) (c e : γ) :
    0 ≤ absolute B u v c e := norm_nonneg _

theorem expansion_le (B : α → α → γ → γ → ℂ)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    ‖expansion B j f p‖ ≤ majorant (absolute B) j f p := by
  induction j with
  | zero => simp [expansion,majorant]
  | succ j ih =>
    rw [expansion,majorant]
    apply le_trans (norm_sub_le _ _)
    refine add_le_add ?_ ((norm_sum_le _ _).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih _ _) (norm_nonneg _)
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih _ _) (norm_nonneg _)

#print axioms XuGap.SeaRoster.absolute
#print axioms XuGap.SeaRoster.absolute_nn
#print axioms XuGap.SeaRoster.expansion_le

end XuGap.SeaRoster
