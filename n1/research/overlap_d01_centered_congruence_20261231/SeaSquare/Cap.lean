import SeaSquare.Band

/-! A single squared row budget controls every profile choice and partition. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
include a in
theorem entry_le (t : ℝ) (f g : Row n) (u : FromFrame I F f) (v : FromFrame I F g)
    (c e : Colour U) : tollK t f g c e ≤ onlyCenter I F t c e := by
  rw [tollK,onlyCenter]
  split
  · rw [weightAt,SeaFour.gain,mirror a g c]
    apply mul_le_mul_of_nonneg_left _ (SeaLocal.weight_nonneg _ _)
    nlinarith only [area_cap I F U c u, area_cap I F U c v,
      sq_nonneg (SeaLocal.component U (SeaRows.dual f) c - SeaLocal.component U (SeaRows.dual g) c)]
  exact le_rfl

section Original
variable (r : FixedRegulator) (V : r.gaugeConfig)
variable (G : ι → Row r.geometry.n) {b : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
def allowanceAt (t : ℝ) (p : Profile V (2*d)) :=
  density r t V * centerCap r V I G t p

include ht hu hb in
theorem frame_path (f : Fin (2*(d+2)) → Row r.geometry.n) (u : ∀ i, FromFrame I G (f i))
    (p : Profile V (2*(d+2))) (h : p ∈ band r V b (d+2) d) :
    PathBound t (allowanceAt I r V G t p) (1+surcharge d t b) (atom r V f p) := by
  refine inflate (band_path r V ht hu hb f p h) ?_
  by_cases e : gaugeDensity r.beta V = 0
  · simp [rawK,allowanceAt,density,e]
  exact mul_le_mul_of_nonneg_left
    (dominate (FromFrame I G) (tollK_nn t) (onlyCenter_nn I G t) (entry_le e I G t)
      (d+2) f p u) (density_nn r V ht hu)

end Original

#print axioms XuGap.SeaSquare.entry_le
#print axioms XuGap.SeaSquare.allowanceAt
#print axioms XuGap.SeaSquare.frame_path

end XuGap.SeaSquare
