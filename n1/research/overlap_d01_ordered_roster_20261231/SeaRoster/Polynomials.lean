import SeaRoster.Slots

/-! Two recursions use the same ordering. Only the real majorant forgets the crossing signs. -/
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
def expansion (B : α → α → γ → γ → ℂ) :
    (j : ℕ) → (Fin (2*j) → α) → (Fin (2*j) → γ) → ℂ
  | 0, _, _ => 1
  | j+1, f, p =>
      B (tip f) (nextToLast f) (tip p) (nextToLast p) * expansion B j (take f) (take p) -
      ∑ i, B (tip f) (take f i) (tip p) (take p i) * expansion B j (bump f i) (bump p i)

def majorant (Q : α → α → γ → γ → ℝ) :
    (j : ℕ) → (Fin (2*j) → α) → (Fin (2*j) → γ) → ℝ
  | 0, _, _ => 1
  | j+1, f, p =>
      Q (tip f) (nextToLast f) (tip p) (nextToLast p) * majorant Q j (take f) (take p) +
      ∑ i, Q (tip f) (take f i) (tip p) (take p i) * majorant Q j (bump f i) (bump p i)

theorem majorant_nn {Q : α → α → γ → γ → ℝ} (h : ∀ f g u v, 0 ≤ Q f g u v)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) : 0 ≤ majorant Q j f p := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih =>
    rw [majorant]
    exact add_nonneg (mul_nonneg (h _ _ _ _) (ih _ _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (h _ _ _ _) (ih _ _))

#print axioms XuGap.SeaRoster.expansion
#print axioms XuGap.SeaRoster.majorant
#print axioms XuGap.SeaRoster.majorant_nn

end XuGap.SeaRoster
