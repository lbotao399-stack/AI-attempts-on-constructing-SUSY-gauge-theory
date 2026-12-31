import SeaRoster.Regular
import SeaRoster.Homogeneity
import SeaRoster.Factor
import SeaRoster.Complete

/-! Identification for positive mass and direct extension to the singular physical endpoint. -/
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
variable (f : Fin (2*d) → Row n) (p : Profile U (2*d))

include ax in
theorem interior (h : Fits p) (hx : 0 ≤ (vacuum U x).re) :
    slice f p x = (spare p x : ℂ) * normal f p x := by
  have e := expansion_scale (D:=turns (U:=U) x) (B:=inverseLine x)
      (fun c : Colour U => (root c x : ℂ)) (fun u v c l => by
        rw [turns,stroke_eq ax,Complex.ofReal_mul]
        rfl) d f p
  have r := congrArg Complex.ofReal (factor ax p h hx)
  rw [real_vacuum U ax.1,toll,Complex.ofReal_mul,Complex.ofReal_prod] at r
  rw [resolved ax,normal,e,← mul_assoc,r]

variable (r : FixedRegulator) (V : r.gaugeConfig)
variable (g : Fin (2*d) → Row r.geometry.n) (q : Profile V (2*d))
variable (e : gaugeDensity r.beta V ≠ 0) (fit : Fits q)

include e fit in
theorem exact_pos (hx : 0 < x) (hu : x ≤ 1) :
    slice g q x = (spare q x:ℂ) * normal g q x :=
  interior ⟨e,hx,hu⟩ g q fit
    (ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta V e x hx hu).le

include e fit in
theorem exact_zero : slice g q 0 = (spare q 0:ℂ) * normal g q 0 := by
  have s := ((continuous_deg (word_deg V (2*d) (fun i => painted (g i) (q i)))).tendsto 0).comp
    grid_limit
  have z := (((Complex.continuous_ofReal.comp (spare_cont q)).mul
    (normal_cont e d g q)).tendsto 0).comp grid_limit
  exact tendsto_nhds_unique (s.congr' (Eventually.of_forall fun i =>
    exact_pos r V g q e fit (grid_pos i) (grid_le i))) z

include e fit in
theorem uncovered {j : Slot r.geometry.n} (w : j ∈ free q) (z : energyEigen V j = 0) :
    slice g q 0 = 0 := by rw [exact_zero r V g q e fit,missed e q w z,Complex.ofReal_zero,zero_mul]

#print axioms XuGap.SeaRoster.interior
#print axioms XuGap.SeaRoster.exact_pos
#print axioms XuGap.SeaRoster.exact_zero
#print axioms XuGap.SeaRoster.uncovered

end XuGap.SeaRoster
