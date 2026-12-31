import SeaRoster.High
import SeaRoster.Envelope

/-! The centered physical kernel at the positive sea mass has no direct contact surcharge. -/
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
def kernelEntry (m : ℝ) (f g : Row n) (c e : Colour U) :=
  if c = e then piece U (center U m) f g c.val else 0

def weightAt (U : Config n) (m c : ℝ) :=
  SeaLocal.weight m c * area I F U c

def onlyCenter (m : ℝ) (c e : Colour U) :=
  if c = e then weightAt I F U m c else 0

theorem weightAt_nn (U : Config n) (m c : ℝ) : 0 ≤ weightAt I F U m c :=
  mul_nonneg (SeaLocal.weight_nonneg _ _) (area_nn _ _ _ _)

theorem onlyCenter_nn (m : ℝ) (c e : Colour U) : 0 ≤ onlyCenter I F m c e := by
  unfold onlyCenter
  split
  · exact weightAt_nn _ _ _ _ _
  exact le_rfl

include ax in
theorem kernel_cap (f g : Row n) (h : FromFrame I F f) (u : FromFrame I F g)
    (c e : Colour U) : ‖kernelEntry x f g c e‖ ≤ onlyCenter I F x c e := by
  unfold kernelEntry onlyCenter
  split
  · have v := block_bound ax f (opposite g) c
    rw [inverse_partner,← weight_component ax _ c.property,mirror ax.1 g c,mul_assoc] at v
    refine v.trans (mul_le_mul_of_nonneg_left ?_ (SeaLocal.weight_nonneg _ _))
    nlinarith only [area_cap I F U c h,area_cap I F U c u,
      sq_nonneg (SeaLocal.component U (SeaRows.dual f) c - SeaLocal.component U (SeaRows.dual g) c)]
  exact (norm_zero).le

#print axioms XuGap.SeaRoster.kernelEntry
#print axioms XuGap.SeaRoster.weightAt
#print axioms XuGap.SeaRoster.onlyCenter
#print axioms XuGap.SeaRoster.weightAt_nn
#print axioms XuGap.SeaRoster.onlyCenter_nn
#print axioms XuGap.SeaRoster.kernel_cap

end XuGap.SeaRoster
