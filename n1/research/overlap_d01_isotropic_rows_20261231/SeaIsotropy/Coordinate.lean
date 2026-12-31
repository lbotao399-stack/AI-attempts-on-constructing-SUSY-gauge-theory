import SeaIsotropy.LocalRows

/-! Comparison with the exact signed supremum in the coordinate theorem. Neither mass has to be the middle one. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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

variable (r : FixedRegulator) (j k : Slot r.geometry.n)

theorem coordinate (q : Spectator (bare r)) (x : ℝ) :
    reading r (readRow (bare r) j) (readRow (bare r) k) q x =
      original r j k x q := rfl

theorem coordinate_interval {x z y e : ℝ} (hy : 0 < y) (hu : y ≤ 1) (b : Budget r y e)
    (hx : x ∈ Set.Icc 0 (y/2)) (hz : z ∈ Set.Icc 0 (y/2)) :
    fullChange r j k x z / SeaZero.volume r 0 ≤
      e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) := by
  have p := select_ok r j k x z
  have a := deterministic r (readRow (bare r) k) (selectChange r j k x z) hy hu b hx hz
    measurable_const (fun _ => (unit_norm k).le) p.1 (fun w => (p.2 w).le)
    (unitRow j) (unit_norm j).le
  change ‖original r j k z _ - original r j k x _‖ ≤ _ at a
  rw [common_difference,change_read,Complex.norm_real,Real.norm_of_nonneg (fullChange_nn _ _ _ _ _)] at a
  exact a

#print axioms XuGap.SeaIsotropy.coordinate
#print axioms XuGap.SeaIsotropy.coordinate_interval

end XuGap.SeaIsotropy
