import SeaRoster.Coordinates

/-! Erasing a contracted pair preserves counting measure without a multiplicity factor. -/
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
variable [Fintype γ] {M : Type*} [AddCommMonoid M]

theorem sum_last (v : γ → γ → (Fin k → γ) → M) :
    ∑ p : Fin (k+2) → γ, v (tip p) (nextToLast p) (take p) =
      ∑ x, ∑ y, ∑ p, v x y p := by
  exact (Equiv.sum_comp (endEquiv k γ) (fun a => v a.1 a.2.1 a.2.2)).trans
    (by simp only [Fintype.sum_prod_type])

theorem sum_other (i : Fin k) (v : γ → γ → (Fin k → γ) → M) :
    ∑ p : Fin (k+2) → γ, v (tip p) (take p i) (bump p i) =
      ∑ x, ∑ y, ∑ p, v x y p := by
  exact (Equiv.sum_comp (moveEquiv i γ) (fun a => v a.1 a.2.1 a.2.2)).trans
    (by simp only [Fintype.sum_prod_type])

#print axioms XuGap.SeaRoster.sum_last
#print axioms XuGap.SeaRoster.sum_other

end XuGap.SeaRoster
