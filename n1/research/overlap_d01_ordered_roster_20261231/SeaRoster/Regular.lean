import SeaRoster.Interior

/-! Continuity of all normalized coefficients before multiplying in the unused factors. -/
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
include a in
theorem turns_cont (f g : Row n) (c e : Colour U) :
    Continuous (fun m => turns m f g c e) := by
  by_cases h : c = e
  · simpa only [turns,stroke,if_pos h] using (read_cont a c.property f (opposite g) plain)
  simp only [turns,stroke,if_neg h]
  exact continuous_const

include a in
theorem normal_cont (j : ℕ) (f : Fin (2*j) → Row n) (p : Profile U (2*j)) :
    Continuous (normal f p) := by
  unfold normal
  induction j with
  | zero => simp only [expansion]; exact continuous_const
  | succ j ih =>
    simp only [expansion]
    refine Continuous.sub ((turns_cont a _ _ _ _).mul (ih _ _)) ?_
    exact continuous_finset_sum _ (fun _ _ => (turns_cont a _ _ _ _).mul (ih _ _))

#print axioms XuGap.SeaRoster.turns_cont
#print axioms XuGap.SeaRoster.normal_cont

end XuGap.SeaRoster
