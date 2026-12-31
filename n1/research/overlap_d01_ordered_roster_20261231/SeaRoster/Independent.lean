import SeaRoster.Choice
import SeaRoster.Erase
import SeaRoster.Multiplicity

/-! A recursive account for one distinguished edge with its own two free labels. -/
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
variable (flag : γ → Bool)
variable [Fintype γ] {T H : ℝ}
def portion (T H : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => T * allowance T H d 0
  | s+1 => T * allowance T H d (s+1) + H * allowance T H d s

theorem portions (T H : ℝ) (j s : ℕ) :
    (1+2*(j:ℝ)) * portion T H j s = allowance T H (j+1) s := by
  cases s with
  | zero => exact (base_bound T H j).symm
  | succ s => exact (two_options T H j s).symm

def together (s : ℕ) (Q : γ → γ → ℝ) (F : (Fin k → γ) → ℝ) (u v : γ)
    (p : Fin k → γ) :=
  passes s ((flag u).toNat + (flag v).toNat + count flag p) (Q u v * F p)

theorem separate (Q : γ → γ → ℝ) (F : (Fin k → γ) → ℝ)
    (b : 0 ≤ T) (hq : ∑ u, ∑ v, Q u v ≤ T) (nn : ∀ p, 0 ≤ F p)
    (h : ∑ p, F p ≤ H) :
    ∑ u, ∑ v, ∑ p, Q u v * F p ≤ T * H := by
  simp_rw [← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  exact mul_le_mul hq h (Finset.sum_nonneg (fun _ _ => nn _)) b

#print axioms XuGap.SeaRoster.portion
#print axioms XuGap.SeaRoster.portions
#print axioms XuGap.SeaRoster.together
#print axioms XuGap.SeaRoster.separate

end XuGap.SeaRoster
