import SeaFour.Line

/-! An undivided four-slot matching. A repeated two-dimensional kernel is grouped before any masking. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f k h l : Row n) (b e : Mark) (ax : Active β U x)
def atom (U : Config n) (f k h l : Row n) (c d : ℝ) (b e : Mark) (m : ℝ) : ℂ :=
  if Available U c d then (reserve U c d m:ℂ) *
    (reading U f k c b m * reading U h l d e m) else 0

include a hc hd in
theorem atom_cont : Continuous (atom U f k h l c d b e) := by
  by_cases w : Available U c d
  · unfold atom
    simp only [if_pos w]
    exact (Complex.continuous_ofReal.comp (reserve_cont U c d)).mul
      ((read_cont a hc f k b).mul (read_cont a hd h l e))
  unfold atom
  simp only [if_neg w]
  exact continuous_const

include ax hc hd in
theorem atom_eq (w : Available U c d) (px : 0 ≤ (vacuum U x).re) :
    atom U f k h l c d b e x =
      vacuum U x * (measuredLine U f k c b x * measuredLine U h l d e x) := by
  have z := congrArg Complex.ofReal (reserve_eq hc hd ax w px)
  rw [real_vacuum U ax.1] at z
  rw [atom,if_pos w,read_eq hc f k ax,read_eq hd h l ax,← z]
  push_cast
  ring

theorem excluded (u : ¬ Available U c d) :
    atom U f k h l c d b e x = 0 := if_neg u

include a in
theorem reserve_path (c d : ℝ) (ht : 0 ≤ t) :
    PathBound t (reserve U c d t) 1 (fun m => (reserve U c d m:ℂ)) :=
  positive_path (v:=reserve U c d) ht (fun _ _ => reserve_nonneg _ _ _ _)
    (fun _ hx _ _ e => reserve_mono a hx.1 e) le_rfl

#print axioms XuGap.SeaFour.atom
#print axioms XuGap.SeaFour.atom_cont
#print axioms XuGap.SeaFour.atom_eq
#print axioms XuGap.SeaFour.excluded
#print axioms XuGap.SeaFour.reserve_path

end XuGap.SeaFour
