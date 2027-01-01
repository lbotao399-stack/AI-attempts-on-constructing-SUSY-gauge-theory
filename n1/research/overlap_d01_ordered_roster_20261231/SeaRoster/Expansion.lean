import SeaRoster.Slots
import SeaRoster.Colour

/-! The contact identity for an arbitrary length and arbitrary ordered colours. -/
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
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
theorem update_paint (f : Fin (k+2) → Row n) (p : Profile U (k+2)) (i : Fin k) :
    Function.update (fun j => painted (take f j) (take p j)) i
      (painted (nextToLast f) (nextToLast p)) =
    (fun j => painted (bump f i j) (bump p i j)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [bump,Function.update_self]
  simp [bump,Function.update_of_ne h]

include ax in
theorem native_step (f : Fin (k+2) → Row n) (p : Profile U (k+2)) :
    slice f p x =
      line (SeaRows.raw U x) (painted (tip f) (tip p)) (painted (nextToLast f) (nextToLast p)) *
        slice (take f) (take p) x -
      ∑ i, line (SeaRows.raw U x) (painted (tip f) (tip p)) (painted (take f i) (take p i)) *
        slice (bump f i) (bump p i) x := by
  let w (i : Fin (k+2)) := painted (f i) (p i)
  have h := OriginalMeasure.field_contact β x U ax.1 (take w) (nextToLast w) (raised U x (tip w))
  rw [raised_inverse ax,show OriginalMeasure.extendTest (take w) (nextToLast w) (tip w) =
    w from join w] at h
  have e (i : Fin k) : Function.update (take w) i (nextToLast w) =
      (fun j => painted (bump f i j) (bump p i j)) := update_paint f p i
  have z (v : Row n) : raised U x (tip w) ⬝ᵥ v =
      line (SeaRows.raw U x) (tip w) v := by rw [raised,line,Matrix.dotProduct_mulVec]
  simp only [e,z] at h
  exact h

#print axioms XuGap.SeaRoster.update_paint
#print axioms XuGap.SeaRoster.native_step

end XuGap.SeaRoster
