import SeaRoster.Coordinates
import SeaRoster.Polynomials

/-! Exactly one multiplier per slot, even for zero multipliers. -/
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
theorem expansion_scale {B D : α → α → γ → γ → ℂ} (w : γ → ℂ)
    (h : ∀ f g u v, D f g u v = w u * w v * B f g u v)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    expansion D j f p = (∏ i, w (p i)) * expansion B j f p := by
  induction j with
  | zero => simp [expansion]
  | succ j ih =>
    rw [expansion,expansion,mul_sub,Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · erw [rotate_product w p,h,ih]
      exact mul_mul_mul_comm _ _ _ _
    apply Finset.sum_congr rfl
    intro i _
    erw [move_product w p i,h,ih]
    exact mul_mul_mul_comm _ _ _ _

theorem majorant_scale {B D : α → α → γ → γ → ℝ} (w : γ → ℝ)
    (h : ∀ f g u v, D f g u v = w u * w v * B f g u v)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    majorant D j f p = (∏ i, w (p i)) * majorant B j f p := by
  induction j with
  | zero => simp [majorant]
  | succ j ih =>
    rw [majorant,majorant,mul_add,Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · erw [rotate_product w p,h,ih]
      exact mul_mul_mul_comm _ _ _ _
    apply Finset.sum_congr rfl
    intro i _
    erw [move_product w p i,h,ih]
    exact mul_mul_mul_comm _ _ _ _

#print axioms XuGap.SeaRoster.expansion_scale
#print axioms XuGap.SeaRoster.majorant_scale

end XuGap.SeaRoster
