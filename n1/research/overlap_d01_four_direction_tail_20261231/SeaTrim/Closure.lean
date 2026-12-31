import SeaTrim.Meshes

/-! Closedness in the scalar budget. Handles a vanishing remainder without dividing by it. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare

theorem close_budget {t B C : ℝ} {f : ℝ → ℂ} {A : ℝ → ℝ} (h : Continuous A)
    (w : ∀ W : ℝ, B < W → PathBound t (A W) C f) :
    PathBound t (A B) C f := by
  have l : Tendsto A (𝓝[>] B) (𝓝 (A B)) := h.continuousWithinAt
  have e : ∀ᶠ W in 𝓝[>] B, PathBound t (A W) C f :=
    (show ∀ᶠ W in 𝓝[>] B, B < W from self_mem_nhdsWithin).mono w
  refine ⟨ge_of_tendsto l (e.mono fun _ a => a.nn), (w (B+1) (by linarith)).cost, ?_, ?_⟩
  · exact fun m hm => ge_of_tendsto l (e.mono fun _ a => a.size m hm)
  exact fun n q s u z => ge_of_tendsto (l.const_mul C)
    (e.mono fun _ a => a.walk n q s u z)

#print axioms XuGap.SeaTrim.close_budget

end XuGap.SeaTrim
