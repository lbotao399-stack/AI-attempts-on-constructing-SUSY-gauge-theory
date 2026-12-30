import SeaFrames.Filter

/-! The original finite set of distinct heights is exactly invariant. In particular no exceptional null set or measurable selection of a basis enters. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {n : ℕ} [NeZero n] (g : Frames n) (U : Config n)

theorem nonzero_point (c : ℝ) :
    filterOp U (fun d => if d = c then 1 else 0) ≠ 0 ↔ c ∈ spectrumRows U := by
  by_cases hc : c ∈ spectrumRows U
  · exact iff_of_true ((point_filter U c hc).symm ▸ present hc) hc
  · simp [filterOp, ite_smul, hc]

theorem same_heights :
    spectrumRows (gauge g U) = spectrumRows U := by
  ext c
  rw [← nonzero_point, ← nonzero_point U, ← turn_filter, map_ne_zero_iff (turn g) (turn g).injective]

theorem turn_height {c : ℝ} (hc : c ∈ spectrumRows U) :
    turn g (heightProjection U c) = heightProjection (gauge g U) c :=
  common_height g U hc (by rwa [same_heights])

#print axioms XuGap.SeaFrames.nonzero_point
#print axioms XuGap.SeaFrames.same_heights
#print axioms XuGap.SeaFrames.turn_height

end XuGap.SeaFrames
