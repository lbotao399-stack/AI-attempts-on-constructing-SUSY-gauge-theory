import SeaRoster.Frame
import SeaRoster.Mirror
import SeaRoster.Native
import SeaRoster.Domination

/-! A common diagonal price for every profile-dependent synthesis. -/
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
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
def coat (U : Config n) (t c : ℝ) := (1 + SeaLocal.weight t c) * area I F U c

def shell (t : ℝ) (c e : Colour U) := if c = e then coat I F U t c else 0

theorem coat_nn (U : Config n) (t c : ℝ) : 0 ≤ coat I F U t c :=
  mul_nonneg (add_nonneg zero_le_one (SeaLocal.weight_nonneg _ _)) (area_nn _ _ _ _)

theorem shell_nn (t : ℝ) (c e : Colour U) : 0 ≤ shell I F t c e := by
  unfold shell
  split
  · exact coat_nn _ _ _ _ _
  exact le_rfl

include a in
theorem shell_cap (t : ℝ) (f g : Row n) (u : FromFrame I F f) (v : FromFrame I F g)
    (c e : Colour U) : price t f g c e ≤ shell I F t c e := by
  rw [price,shell]
  split
  · rw [coat,SeaFour.gain,mirror a g c]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (SeaLocal.weight_nonneg _ _))
    nlinarith only [area_cap I F U c u, area_cap I F U c v,
      sq_nonneg (SeaLocal.component U (SeaRows.dual f) c - SeaLocal.component U (SeaRows.dual g) c)]
  exact le_rfl

def capAt (t : ℝ) (p : Profile U (2*d)) :=
  majorant (fun (_ _ : Unit) => shell I F t) d (fun _ => ()) p

include a in
theorem cap_at (t : ℝ) (f : Fin (2*d) → Row n) (h : ∀ i, FromFrame I F (f i))
    (p : Profile U (2*d)) : majorant (price t) d f p ≤ capAt I F t p :=
  dominate (FromFrame I F) (price_nn t) (shell_nn I F t) (shell_cap a I F t) d f p h

#print axioms XuGap.SeaRoster.coat
#print axioms XuGap.SeaRoster.shell
#print axioms XuGap.SeaRoster.coat_nn
#print axioms XuGap.SeaRoster.shell_nn
#print axioms XuGap.SeaRoster.shell_cap
#print axioms XuGap.SeaRoster.capAt
#print axioms XuGap.SeaRoster.cap_at

end XuGap.SeaRoster
